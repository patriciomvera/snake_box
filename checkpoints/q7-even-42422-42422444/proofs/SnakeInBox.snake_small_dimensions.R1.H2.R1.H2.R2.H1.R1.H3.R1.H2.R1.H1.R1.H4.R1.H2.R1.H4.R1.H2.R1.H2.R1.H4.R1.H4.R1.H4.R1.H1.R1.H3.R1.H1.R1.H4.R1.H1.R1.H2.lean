import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s28369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 6375612447) (lf 810742494416699432) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 128650914381926) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245323) (lf 882793492458700832) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 79791760605864921497911300) (lf 954862086377865268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11208507526) (lf 94563771875372) (lf 11208507526) (lf 11208507526)) (node (lf 57729796874249) (lf 7453367386077380771848) (lf 57729796874249) (lf 57729796874249)) (node (lf 991297) (lf 891809488611885104) (lf 991297) (lf 991297))) (node (node (lf 2214731789) (lf 1080983764853276683) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 125351036977206) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 7453250294686092181516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3309863)) (node (node (lf 18143619751945) (lf 116554004594712) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366241058964) (lf 1026940568519524416) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832738461) (lf 693636809745448982) (lf 14832738461) (lf 14832738461)) (lf 3260753))) (node (node (node (lf 1204357) (lf 116557561364504) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 102258474139688) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907571876035) (lf 5682263782215928414216) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 882795691481956388) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 31338833158153) (lf 1026915281094344748) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 5682263784414951669772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3293449) (lf 111057654333496) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 85765531074584) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 131949449314358) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 5903633724897170210836) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244337)) (node (node (lf 32437539397651) (lf 1080949679992406044) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023607) (lf 918844283200045128) (lf 66524816023607) (lf 66524816023607)) (node (lf 57731139264581) (lf 7453250300183650320406) (lf 57731139264581) (lf 57731139264581)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 1080949679992307723) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 131948912050216) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 5903651732698609958920) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 7453277330577507614758) (lf 16175194319) (lf 16175194319))) (node (node (lf 6346382602072256233604) (lf 9060532288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 981883680853590068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 5682272791614206427148) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227925) (lf 909835981749305414) (lf 3227925) (lf 3227925))) (node (node (lf 83418980732527781374738436) (lf 94562295316504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 1053944575440011322) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603545) (lf 738671706507608084) (lf 48934106603545) (lf 48934106603545)) (lf 3473723)) (node (node (lf 8043618171440365453450) (lf 85769960472604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 954875279242330188) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 891795194960723990) (lf 61029808136231) (lf 61029808136231)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 128650914381864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 6494019600652427411464) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175186096) (lf 891803992664358950) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187975) (lf 109959216431111) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 98964100268084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 720652909951582220) (lf 1695823) (lf 1695823)) (lf 3326235)) (node (node (lf 84023517438318590189256710) (lf 109955995140120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 131953275011216) (lf 1053954470104891456) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224209946) (lf 7305793440084505690132) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293511)) (node (node (lf 88521223348365) (lf 918820093944234012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 1080980466855444564) (lf 12685058221) (lf 12685058221)) (node (lf 62129454227497) (lf 7453250302382673575962) (lf 62129454227497) (lf 62129454227497)) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 94563771711528) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (node (lf 130857723322538) (lf 891800692518862880) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 900799099506311300) (lf 1053941278180196404) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31338833174565) (lf 1053936877918748716) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 882780300735184904) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 3195139) (lf 104460584468536) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 125353386246244) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 8053588022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 891789696731381772) (lf 5839167571) (lf 5839167571)) (lf 3162411)) (node (node (lf 48929945329673) (lf 116556286296088) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772698647) (lf 119854821228608) (lf 31339772698647) (lf 31339772698647)) (node (lf 1576312102422429726) (lf 7010483406417541988374) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3391829))) (node (node (node (lf 1204359) (lf 9328967704) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 131948911968296) (lf 10805813393) (lf 10805813393)) (node (lf 125907840344261) (lf 7231790284410349322248) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856929895) (lf 1071946878650089508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42333143932933) (lf 102262634921995) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728186064937) (lf 98960341909556) (lf 57728186064937) (lf 57728186064937)) (node (lf 129206375243971) (lf 6272559594774731063308) (lf 129206375243971) (lf 129206375243971)) (node (lf 3244301) (lf 130849266450488) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 1026922976333267002) (lf 11879702699) (lf 11879702699)) (node (lf 120960776315076) (lf 6125012668180596998164) (lf 120960776315076) (lf 120960776315076)) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 8633850931400998748188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953542185) (lf 1080973869248593992) (lf 35737953542185) (lf 35737953542185)) (node (lf 13134550210374361710628) (lf 882787994900561942) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 3624206347) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 1080973869248479272) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 7969714090555602108424) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080995317913600174) (lf 891803990382542886) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7527046286980775231620) (lf 128652189450304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 1080962874132135988) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495237412451287052) (lf 7453160222693544607756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227927) (lf 108858631127110) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 98959670804504) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 109956934729792) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865737) (lf 765693304271880212) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 18143888236557) (lf 954848888547180572) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 112158239932492) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129454243941) (lf 972859989864153110) (lf 62129454243941) (lf 62129454243941)) (lf 3457383))) (node (node (node (lf 188423) (lf 918828887084204043) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 810742497772208172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7231916385199915925512) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 1071950177184972842) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 1026932871938015243) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 1026919679140855860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 6272631652368769122316) (lf 7449747535) (lf 7449747535)) (lf 3473693)) (node (node (lf 10134634630) (lf 119852807749656) (lf 10134634630) (lf 10134634630)) (node (lf 3959873587) (lf 981901273039798336) (lf 3959873587) (lf 3959873587)) (node (lf 14765744282) (lf 891794095449096212) (lf 14765744282) (lf 14765744282)) (lf 3195211)) (node (node (lf 121506840682637) (lf 8855392004271011168284) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8053899350) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 84667764506650) (lf 66528037642313) (lf 66528037642313)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 85771235328024) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 98959670804520) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 6272523563778688778248) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177963) (lf 7231871364596804927524) (lf 16175177963) (lf 16175177963))) (node (node (lf 109960827576452) (lf 98965375615028) (lf 109960827576452) (lf 109960827576452)) (node (lf 26940786663433) (lf 900814491527741484) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 891787499989942280) (lf 119310502109321) (lf 119310502109321)) (node (lf 3350935) (lf 107759119401016) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 9329115238) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 1053958868151468086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 76972793724940) (lf 5839151123) (lf 5839151123)) (lf 3375405)) (node (node (lf 48932092911641) (lf 8053768216) (lf 48932092911641) (lf 48932092911641)) (node (lf 11437233557518980268054) (lf 125352379449408) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14765719712) (lf 720658410730946582) (lf 14765719712) (lf 14765719712)) (lf 3539285))) (node (node (node (lf 1335435) (lf 85771235426332) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 109955995140136) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 666607517949919240) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833839) (lf 882795693226885156) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017446539126980612) (lf 109960491499584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 89464347826474012186542088) (lf 837768491032854580) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162383) (lf 909831583702794302) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 94560953106456) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 102262634971194) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 7453178241490100633620) (lf 52232775721031) (lf 52232775721031)) (lf 3522869)) (node (node (lf 120407194837147) (lf 7822230220953321111580) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119913) (lf 1026930673049174088) (lf 66524279119913) (lf 66524279119913)) (node (lf 15839568068) (lf 972859988790149142) (lf 15839568068) (lf 15839568068)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 112155286634507) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 8053768232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 6493992579054663139336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210993) (lf 91265773797414) (lf 7584210993) (lf 7584210993))) (node (node (lf 647185) (lf 9060679744) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 8855337974269622157364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 6125012663782550487052) (lf 130305886871693) (lf 130305886871693)) (node (lf 3408153) (lf 111056983294026) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 1026919677798285336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91882494649641645491159056) (lf 1053952271081603136) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12691760790363645214744) (lf 882786895388934164) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195205)) (node (node (lf 1279039888305635340) (lf 85768752594972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466222637226) (lf 1080980466318360660) (lf 104466222637226) (lf 104466222637226)) (node (lf 66528037642343) (lf 7010483408616565243930) (lf 66528037642343) (lf 66528037642343)) (lf 3342697))) (node (node (node (lf 1237127) (lf 1053936880133685292) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 94562295398444) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 855758700152291336) (lf 48933703852101) (lf 48933703852101)) (node (lf 1693419987324829752) (lf 909823886718599216) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1433735) (lf 112159246712908) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 1080962874669400116) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 7453223273088327909388) (lf 6375989319) (lf 6375989319)) (lf 3211553)) (node (node (lf 31337759301653) (lf 131948912050200) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387139475112869924) (lf 1080980466318344256) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853205) (lf 909808493958610964) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 8117414157133615939732) (lf 8855419025868775440412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 1026940569861783642) (lf 12819325103) (lf 12819325103)) (node (lf 108807456308923179341512744) (lf 7305793443383040573466) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 102263909990424) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 98961818288168) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 7453115184498247565320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177957) (lf 7453250307880231714852) (lf 16175177957) (lf 16175177957))) (node (node (lf 352267) (lf 9060679734) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 8634031084182186917932) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746287240) (lf 972852292611670024) (lf 118760746287240) (lf 118760746287240)) (node (lf 3178761) (lf 108858631045176) (lf 3178761) (lf 3178761))) (node (node (lf 10805715081) (lf 128652189565034) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 119854821228598) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 891789697402585100) (lf 46734814781461) (lf 46734814781461)) (lf 3506477)) (node (node (lf 84628054252200188107210760) (lf 128650914381848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 1080992560946430016) (lf 31339772813337) (lf 31339772813337)) (node (lf 6913040483) (lf 7010510428015306260502) (lf 6913040483) (lf 6913040483)) (lf 3227993))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 119852807749672) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 7010438362724686807048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503516619794991923246) (lf 972867686445547556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479126669) (lf 119856096297024) (lf 112710479126669) (lf 112710479126669)) (node (lf 58826892337187) (lf 900818886352961588) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058123378647646346) (lf 7969660049559096819724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3293455) (lf 972885277557784644) (lf 3293455) (lf 3293455))) (node (node (lf 46731190542357) (lf 109955994943512) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 102262635151418) (lf 16040452263) (lf 16040452263)) (node (lf 12617996333166656798742) (lf 720657307998093332) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3522871)) (node (node (lf 120409073868947) (lf 810733702887145500) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023577) (lf 109959216676936) (lf 66524816023577) (lf 66524816023577)) (node (lf 129757741613220) (lf 855766399552307222) (lf 129757741613220) (lf 129757741613220)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 131948911853579) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1080989262411497512) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263053914246) (lf 6494001586253917896712) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192107185) (lf 7453340380972290916390) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647199) (lf 981894679258415176) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 7305604284502109274124) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162395)) (node (node (lf 954862087519248516) (lf 109955995058200) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 131953275027628) (lf 112155958018112) (lf 131953275027628) (lf 131953275027628)) (node (lf 14564360392) (lf 972858889278521364) (lf 14564360392) (lf 14564360392)) (lf 3162439)) (node (node (lf 88521223397517) (lf 7822320292945868685340) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155389082) (lf 8634103163766457532500) (lf 104466155389082) (lf 104466155389082)) (node (lf 66527500754985) (lf 7453223280784909303834) (lf 66527500754985) (lf 66527500754985)) (lf 3457387))) (node (node (node (lf 40133852209157) (lf 98960341893131) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952419553286) (lf 837764096744439852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 972852292208754696) (lf 48933166948361) (lf 48933166948361)) (node (lf 15839494332) (lf 7305766433879904206896) (lf 15839494332) (lf 15839494332))) (node (node (lf 1695919) (lf 131948912230411) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 112155286831158) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 7010510422517748121612) (lf 16040714443) (lf 16040714443)) (lf 3309861)) (node (node (lf 48930482233367) (lf 981894675969933336) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 6845808704) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810637) (lf 972858889681436692) (lf 1810637) (lf 1810637)) (lf 3539277)) (node (node (lf 1302559) (lf 1053928081826037788) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 1080989262411513956) (lf 4362592289) (lf 4362592289)) (node (lf 1630363545429098570) (lf 7453223284083444187168) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 94561624227880) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 131949449314406) (lf 5033730115) (lf 5033730115)) (node (lf 130307900137643) (lf 972865486348288032) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 79791760605869319544422404) (lf 981883684142137396) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11678310534) (lf 981879282807078956) (lf 11678310534) (lf 11678310534)) (node (lf 57730333745161) (lf 882780299124572168) (lf 57730333745161) (lf 57730333745161)) (node (lf 925761) (lf 891809490222497840) (lf 925761) (lf 925761))) (node (node (lf 3288473613) (lf 119854821228555) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 6845628470) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 792710503989641228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326247)) (node (node (lf 31338296188949) (lf 1026937269984591896) (lf 31338296188949) (lf 31338296188949)) (node (lf 103366241058964) (lf 119853613269056) (lf 103366241058964) (lf 103366241058964)) (node (lf 52232909938767) (lf 7010456384819777716246) (lf 52232909938767) (lf 52232909938767)) (lf 3293521))) (node (node (node (lf 1335429) (lf 119855827861528) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808763408) (lf 4295409704) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289283) (lf 5903624711100845686792) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 891802890870915108) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 1053944576715079738) (lf 1663115) (lf 1663115)) (node (lf 57728185999397) (lf 94566053888044) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233317385855918090) (lf 5903624713299868942348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3326217) (lf 6979977272) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 85766202163224) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 900822184887844922) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 675621311724306452) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309873)) (node (node (lf 50031738724379) (lf 85769960357916) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772715033) (lf 954873077937373256) (lf 31339772715033) (lf 31339772715033)) (node (lf 57731139018789) (lf 792716001547780118) (lf 57731139018789) (lf 57731139018789)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 85769960259595) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 8053588008) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 693629113164054536) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194287) (lf 792724800862027814) (lf 16175194287) (lf 16175194287))) (node (node (lf 7526974222789667537028) (lf 6845628427) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1026919677798383668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 675616913677795340) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326229) (lf 909835982688829510) (lf 3326229) (lf 3326229))) (node (node (lf 99516339626131) (lf 954857684640038936) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 1080966173204283450) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 7231862348601457147924) (lf 66526426882121) (lf 66526426882121)) (lf 3506491)) (node (node (lf 8043618172539877081226) (lf 837755300651417628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 112158239801420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208364209916567371846) (lf 891795196571336726) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 837764098019508268) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049378) (lf 131949449314344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 7305676339897124077576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175169712) (lf 7305703380186586021930) (lf 16175169712) (lf 16175169712))) (node (node (lf 1302673) (lf 109960223457352) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 8412697181293080428596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7305631306099873546252) (lf 5436465227) (lf 5436465227)) (lf 3375389)) (node (node (lf 84023517546408279781031942) (lf 112155286831128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 1080976068271767616) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 7453367392674450538516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663)) (node (node (lf 103914654638229) (lf 8412670146501176623132) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 1080983764853276758) (lf 12685058205) (lf 12685058205)) (node (lf 66527500738633) (lf 7305703371390492999706) (lf 66527500738633) (lf 66527500738633)) (lf 3309935)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 6375596055) (lf 1026915279751708712) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458493610) (lf 891800694129475616) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 900799099506311300) (lf 1080962874132037643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 1080958476085624876) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 891787498379329544) (lf 119310502125765) (lf 119310502125765)) (node (lf 3252619) (lf 891820483057057848) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 125352379449355) (lf 5435957257) (lf 5435957257)) (node (lf 8707655931444491223180) (lf 1080973869248479286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 909804095509299212) (lf 6107603027) (lf 6107603027)) (lf 3195179)) (node (node (lf 48932092846101) (lf 125351037157400) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638307581975) (lf 125351171489856) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102153994270) (lf 7231844335302459260950) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3424597))) (node (node (node (lf 1335431) (lf 128652189450264) (lf 1335431) (lf 1335431)) (node (lf 88521290514576) (lf 8053506088) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377215173) (lf 7305577260705321746440) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856929871) (lf 7453340379872779288612) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 42334217805837) (lf 102263910498362) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 98961818304564) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314784459) (lf 6493920523659648335884) (lf 129207314784459) (lf 129207314784459)) (node (lf 3260685) (lf 130849266532408) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 1026906483658555416) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 102261427011642) (lf 11879702695) (lf 11879702695)) (node (lf 120960776315028) (lf 6272586620770541846548) (lf 120960776315028) (lf 120960776315028)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 774704905868115996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953542169) (lf 109959216545864) (lf 35737953542169) (lf 35737953542169)) (node (lf 1603336999258325028) (lf 891795194289520662) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 4295294983) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 109959216431144) (lf 29140078338053) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 720650714149552136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 909818389160460326) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 131948912050187) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 98964100087860) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 675616915288408076) (lf 130305886871749) (lf 130305886871749)) (node (lf 3277079) (lf 972886377472131142) (lf 3277079) (lf 3277079))) (node (node (lf 117110136348821) (lf 98960341893144) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 981894675969933376) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972287513) (lf 7453250299084138692628) (lf 48933972287513) (lf 48933972287513)) (lf 3408193)) (node (node (lf 15944730714125) (lf 85767678853148) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 1053954471044661324) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 6125039693076896153626) (lf 66527500755045) (lf 66527500755045)) (lf 3539303))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 8633886968994110799916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745223) (lf 7305703361494888349704) (lf 57730333745223) (lf 57730333745223)) (node (lf 203416228479026) (lf 891806190077001770) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 1433739) (lf 1053954470104891403) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 1053941275965571124) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 738667308461096972) (lf 5302214727) (lf 5302214727)) (lf 3490077)) (node (node (lf 10604437638) (lf 125351036977176) (lf 10604437638) (lf 10604437638)) (node (lf 3691405347) (lf 1026937269984591936) (lf 3691405347) (lf 3691405347)) (node (lf 120960977551514) (lf 7969885233938512265236) (lf 120960977551514) (lf 120960977551514)) (lf 3244363)) (node (node (lf 103914386137229) (lf 954848890963263516) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 128650914381910) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642281) (lf 972862187813404698) (lf 66528037642281) (lf 66528037642281)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 9328459800) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 837768490630152232) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726117) (lf 7453232293481722200100) (lf 15906726117) (lf 15906726117))) (node (node (lf 1138699) (lf 9060220982) (lf 1138699) (lf 1138699)) (node (lf 57727649128487) (lf 918828888829296684) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746303684) (lf 909801896888844296) (lf 118760746303684) (lf 118760746303684)) (node (lf 3514795) (lf 909835981346619448) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 1080992560946429963) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 116556286296118) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1071933684510556172) (lf 6107586627) (lf 6107586627)) (lf 3391789)) (node (node (lf 48932092846089) (lf 119854821228568) (lf 48932092846089) (lf 48932092846089)) (node (lf 11437260579666835849238) (lf 128649974825024) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1802400) (lf 738672806019235862) (lf 1802400) (lf 1802400)) (lf 3359063))) (node (node (node (lf 1597579) (lf 810733704162213916) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 112155286831144) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 666607518621007880) (lf 125908377182341) (lf 125908377182341)) (node (lf 110620845065368920025317422) (lf 882795693897973796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017453136398098442) (lf 112155286831115) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 89464347826477860678582280) (lf 837768492509249588) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8043708269824413548682) (lf 7305577262904345001996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3211535) (lf 891820483728162884) (lf 3211535) (lf 3211535))) (node (node (lf 15944596496403) (lf 98959536488472) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226795) (lf 900822188109135930) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 7969687075554907602964) (lf 52232775720983) (lf 52232775720983)) (lf 3359031)) (node (node (lf 102814874558611) (lf 8412526031313100505116) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119897) (lf 8855464086054305038408) (lf 66524279119897) (lf 66524279119897)) (node (lf 15839568036) (lf 82469680775190) (lf 15839568036) (lf 15839568036)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 1026940568519524392) (lf 99517413499043) (lf 99517413499043)) (node (lf 927851487757353094) (lf 738665109437841416) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856716849) (lf 91266444886054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253963) (lf 8053587979) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 900818889574252596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 6272586616372495335436) (lf 121509793800333) (lf 121509793800333)) (node (lf 3424537) (lf 118754235842640) (lf 3424537) (lf 3424537))) (node (node (lf 954862087519248530) (lf 1080962874132037656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030849709) (lf 1080973869248479296) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900403601495359512) (lf 891794094777892884) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227973)) (node (node (lf 1279038238836817932) (lf 1053928081825726492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466222637210) (lf 116556286312532) (lf 104466222637210) (lf 104466222637210)) (node (lf 62129454243913) (lf 7305631313796454940698) (lf 62129454243913) (lf 62129454243913)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 94563771793452) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 882780298319167496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941725) (lf 96762392412208) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 1053958868151468043) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 102258876825654) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 8781388846397831544844) (lf 7449731143) (lf 7449731143)) (lf 3244321)) (node (node (lf 48929945346069) (lf 8053587992) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387139475112869908) (lf 116556286296128) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853197) (lf 7969903248337021779988) (lf 14832853197) (lf 14832853197)) (lf 3440973)) (node (node (lf 8117414157133615939724) (lf 981870488727535644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 119854821326938) (lf 12819325087) (lf 12819325087)) (node (lf 108807751488355205487591464) (lf 7453376403172240179226) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328656408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 981883680853491752) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 630578719991365640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177933) (lf 792723698129174564) (lf 16175177933) (lf 16175177933))) (node (node (lf 614411) (lf 9329115190) (lf 614411) (lf 614411)) (node (lf 31339370061861) (lf 954857687056285740) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 972852293282758664) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 1071965570347876408) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 131950456012912) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 125352379449398) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 891789699013197836) (lf 48933972254741) (lf 48933972254741)) (lf 3522861)) (node (node (lf 84628054252200188107194376) (lf 131949449314328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 128650914381888) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181475939) (lf 7305658333195195957270) (lf 7181475939) (lf 7181475939)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 125351036977192) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 7305586267904576503816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175194347) (lf 765703199876530214) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552868493) (lf 125351036977159) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 918833285130879028) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 666609716973174796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3326223) (lf 107758448410692) (lf 3326223) (lf 3326223))) (node (node (lf 46732801155093) (lf 5771690008) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 981886981401952314) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 7305631310497920057364) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 85766202376220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279021593) (lf 1053952272021405768) (lf 66524279021593) (lf 66524279021593)) (node (lf 61029942616135) (lf 7453367393773962166294) (lf 61029942616135) (lf 61029942616135)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 9060679720) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 125352379449384) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 747672308692598792) (lf 1646665) (lf 1646665)) (node (lf 16175186156) (lf 855775195645329446) (lf 16175186156) (lf 16175186156))) (node (node (lf 647215) (lf 1053952271081603083) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8634031088580233429044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 7453178237092054122508) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3195163)) (node (node (lf 30238650343447) (lf 8053506072) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 981896874993221696) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 81370169147412) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 103914654638235) (lf 900805693153017884) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 1026937271326900308) (lf 12685107381) (lf 12685107381)) (node (lf 57731273269289) (lf 747682204297248794) (lf 57731273269289) (lf 57731273269289)) (lf 3506539))) (node (node (node (lf 40134926082057) (lf 98965375156276) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 900814488306450476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 74773770469384) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958079) (lf 7305793455477668479024) (lf 1958079) (lf 1958079))) (node (node (lf 7600842271574581133446) (lf 9060679766) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 116553870213174) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (lf 3162407)) (node (node (lf 31337759301641) (lf 1080973869248479256) (lf 31337759301641) (lf 31337759301641)) (node (lf 12617949348) (lf 128649974693952) (lf 12617949348) (lf 12617949348)) (node (lf 1810589) (lf 972858890352525332) (lf 1810589) (lf 1810589)) (lf 3178833)) (node (node (lf 2214846491) (lf 85769960865820) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 125352379465828) (lf 4362477601) (lf 4362477601)) (node (lf 1630363545429098538) (lf 747685502832132128) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 94562295316520) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1080992561483350122) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 87967910002720) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 79791760605869320014209030) (lf 1026919677798285323) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95668720124038) (lf 1026915279751872556) (lf 95668720124038) (lf 95668720124038)) (node (lf 99135754527527676485877828) (lf 7969876220142187741192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 3162371) (lf 972874283515314224) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1053967664244621323) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 128649974513718) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220432) (lf 792710507210866700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3408169)) (node (node (lf 48930482233365) (lf 116555078336536) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638441930791) (lf 1053962166686400576) (lf 34638441930791) (lf 34638441930791)) (node (lf 1576312102422495310) (lf 7305604289999667413014) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3342673))) (node (node (node (lf 1597573) (lf 119856096296984) (lf 1597573) (lf 1597573)) (node (lf 10625612834976674545680) (lf 109955995058216) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 125908377182403) (lf 666607515399782408) (lf 125908377182403) (lf 125908377182403)) (node (lf 8855504637150434525356) (lf 90165322645540) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 1080966172666970123) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 1053936878858616876) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178765) (lf 118754235842616) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 900805692213133336) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 102260353269818) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 7010438369321756573716) (lf 119311307415701) (lf 119311307415701)) (lf 3326257)) (node (node (lf 50031738707987) (lf 774704902110019612) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 954873080219074632) (lf 66524279136297) (lf 66524279136297)) (node (lf 1603338648727339076) (lf 7305703369191469744150) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 94560953106443) (lf 4630585349) (lf 4630585349)) (node (lf 24741763391493) (lf 1026930672914726952) (lf 24741763391493) (lf 24741763391493)) (node (lf 56630687899719) (lf 7305604282303086018568) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943823) (lf 855775192826708006) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046280383705464964) (lf 9328967744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 98962892128308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 7231799293808627335180) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162391) (lf 972886377069412422) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283283) (lf 94563771711512) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941055115281) (lf 918844280247222336) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106505241) (lf 7453223277486374420500) (lf 48934106505241) (lf 48934106505241)) (lf 3522875)) (node (node (lf 1286173) (lf 900805692213428252) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 981896877006602316) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208364209916567371814) (lf 909809593470238742) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3359079))) (node (node (node (lf 1105927) (lf 94562295316491) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 810742495222071340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 7453250292487068925960) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 909820588183715882) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 109959216431115) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 981883682867068980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 7453205258689818394636) (lf 5436465223) (lf 5436465223)) (lf 3391773)) (node (node (lf 86871553228934) (lf 116553870213144) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959857203) (lf 112158239719488) (lf 3959857203) (lf 3959857203)) (node (lf 121510733373595) (lf 882786896194338836) (lf 121510733373595) (lf 121510733373595)) (lf 3457353)) (node (node (lf 121506840682645) (lf 954848889755303964) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 119854821228630) (lf 12684992669) (lf 12684992669)) (node (lf 66527500738601) (lf 891797393312776218) (lf 66527500738601) (lf 66527500738601)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 9059893259) (lf 548871) (lf 548871)) (node (lf 6375858207) (lf 1080958476085461032) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 129758144315562) (lf 6494001601647080685604) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 109960357789828) (lf 98965107179572) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727112241189) (lf 94566053576748) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 7969885227341442498568) (lf 110514274869385) (lf 110514274869385)) (node (lf 3318163) (lf 909834881834975288) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 125353654681700) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 109959216431158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 76971183112204) (lf 6107619411) (lf 6107619411)) (lf 3244331)) (node (node (lf 31338296188937) (lf 6845808664) (lf 31338296188937) (lf 31338296188937)) (node (lf 11437260579666835947558) (lf 1053967664244621376) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832836769) (lf 7453205264187376533526) (lf 14832836769) (lf 14832836769)) (lf 3473749))) (node (node (node (lf 1597575) (lf 9060679704) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 102258876825640) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 666607517010395144) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856897071) (lf 7305793448880598712356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 109955995140103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57728185999369) (lf 1026919677798301748) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509461699) (lf 666609714423037964) (lf 129206509461699) (lf 129206509461699)) (node (lf 3293453) (lf 891817185193279550) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 1080949679992307736) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1053944574500143162) (lf 12819243183) (lf 12819243183)) (node (lf 120960574849172) (lf 693635710233821204) (lf 120960574849172) (lf 120960574849172)) (lf 3473717)) (node (node (lf 87421711769747) (lf 810733699129049116) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023605) (lf 8855419050058031251528) (lf 66524816023605) (lf 66524816023605)) (node (lf 1603338648727093284) (lf 909809593067438102) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 9060220968) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 112158239719464) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 6125057697579801018376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913489) (lf 91264834273318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139271) (lf 131950724382784) (lf 139271) (lf 139271)) (node (lf 129205167022243) (lf 7822320306140008218676) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 675616916899020812) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293463) (lf 972886378143219782) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283269) (lf 900818886352863256) (lf 117110136283269) (lf 117110136283269)) (node (lf 91880723694654925561987088) (lf 1026930672914726976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 792714902036152340) (lf 66526426865689) (lf 66526426865689)) (lf 3547567)) (node (node (lf 18143888187405) (lf 981870486714056732) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 1080976068808933452) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731273498697) (lf 6272613645666841002010) (lf 57731273498697) (lf 57731273498697)) (lf 3228009))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 8855247897879028072492) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 792708306576998408) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032793) (lf 909820590197129258) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695883) (lf 1053954472319729740) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 98964100399156) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 7231862344203410636812) (lf 6375989323) (lf 6375989323)) (lf 3522845)) (node (node (lf 18143619768341) (lf 6845628440) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 116555078336576) (lf 3691405331) (lf 3691405331)) (node (lf 120960977551514) (lf 891794096388620308) (lf 120960977551514) (lf 120960977551514)) (lf 3342667)) (node (node (lf 6936696433977169445004) (lf 1080949679992782876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244511) (lf 131949449314390) (lf 35738356244511) (lf 35738356244511)) (node (lf 62129453998121) (lf 84668704030746) (lf 62129453998121) (lf 62129453998121)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 94567328481304) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 98960341893160) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 630578718380752904) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726093) (lf 747687705076613156) (lf 15906726093) (lf 15906726093))) (node (node (lf 106507) (lf 4295409675) (lf 106507) (lf 106507)) (node (lf 31338833174537) (lf 918828890037256236) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514207752328) (lf 972852292208951304) (lf 110514207752328) (lf 110514207752328)) (node (lf 3547567) (lf 108857020432440) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 128651921129578) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8053768246) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 7453340366678639755276) (lf 6107586579) (lf 6107586579)) (lf 3440941)) (node (node (lf 84628054252200188107210772) (lf 125352379449368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558581) (lf 131948912361536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1769632) (lf 7231862349700968775702) (lf 1769632) (lf 1769632)) (lf 3424599))) (node (node (node (lf 1335443) (lf 85766202163211) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 116553870213160) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 5903633718300100444168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503521126143666798638) (lf 8781532974780047196196) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81000834017453136196747268) (lf 112159514787904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 837768493582991412) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 7453151215494289850380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3244303) (lf 891820484667686980) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 3624206360) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 918836586618650682) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 6125039689778361270292) (lf 52232641372183) (lf 52232641372183)) (lf 3408183)) (node (node (lf 120409073885339) (lf 8633886960198017777692) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953443865) (lf 1026930674257133640) (lf 35737953443865) (lf 35737953443865)) (node (lf 15369535652) (lf 82470351863830) (lf 15369535652) (lf 15369535652)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 125351036780555) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 119854821228584) (lf 125905692565667) (lf 125905692565667)) (node (lf 109964519030918) (lf 7453223270889304653832) (lf 109964519030918) (lf 109964519030918)) (node (lf 62129454063665) (lf 1071947978161717286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385035) (lf 9329115200) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 8633995059783214399540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 693631312187310092) (lf 130305886822541) (lf 130305886822541)) (lf 3490073)) (node (node (lf 954862087049461892) (lf 98964099989528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 109959216431168) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601361141784) (lf 909808493555810324) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260741)) (node (node (lf 1279039888305586188) (lf 1080949679992602652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855787295844155546) (lf 8855419056655101018196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 62129454243881) (lf 7453205266386399789082) (lf 62129454243881) (lf 62129454243881)) (lf 3391851))) (node (node (node (lf 1630343) (lf 94566053412875) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 94566053494828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 891787497708126216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941693) (lf 96764003024944) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 1080980466318344203) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 102262634922038) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 6494001588452941152268) (lf 7449862223) (lf 7449862223)) (lf 3277089)) (node (node (lf 18143619768329) (lf 954873077803057176) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 119852807929920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853149) (lf 972858889278717972) (lf 14832853149) (lf 14832853149)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 8634103132980131954716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015844126878) (lf 1053962167626055770) (lf 105015844126878) (lf 105015844126878)) (node (lf 1925227) (lf 891797393983979546) (lf 1925227) (lf 1925227)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 109960491499544) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 1080962874132037672) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943860034904068) (lf 630578721601978376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177901) (lf 7453277329477995986980) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155211) (lf 102263910039610) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 94566053756972) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 74773770780680) (lf 58829979623499) (lf 58829979623499)) (node (lf 3227913) (lf 111056043720760) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 131949449314315) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 8053899318) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 909804097522712588) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178801)) (node (node (lf 1269787) (lf 85766202261532) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 131949449314368) (lf 35737953558569) (lf 35737953558569)) (node (lf 7181492323) (lf 7969741119849947774998) (lf 7181492323) (lf 7181492323)) (lf 3342681))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 1089541) (lf 1089541)) (node (lf 24741763391523) (lf 6845628456) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670172895966150788) (lf 7969669054559328321544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192090831) (lf 7010528451209908797478) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112710479093893) (lf 125351036977163) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831894059) (lf 954862082686713908) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 666609717644263436) (lf 1679437) (lf 1679437)) (node (lf 3178773) (lf 107759119499332) (lf 3178773) (lf 3178773))) (node (node (lf 46732801187861) (lf 131948911853592) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1026922977675739194) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 7453205263087864905748) (lf 48934106603593) (lf 48934106603593)) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 954848888547098652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1080973869785677896) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 882787995705966614) (lf 61029942616103) (lf 61029942616103)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 8053391371) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 131948912361512) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7010510420318724866056) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507124990128) (lf 7453376409769309945894) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 1080973870792310856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 8855392017465150701620) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 6125039685380314759180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244315)) (node (node (lf 47832447000599) (lf 102258876825624) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 1026932871938015296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 81370840236052) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 121506840682651) (lf 900805695434719260) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107373) (lf 116556286443604) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642341) (lf 7010510430214329516058) (lf 66528037642341) (lf 66528037642341)) (lf 3539307))) (node (node (node (lf 79790579942186610048679940) (lf 918833285130780683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668720124038) (lf 918828887084367916) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333810761) (lf 7305766411889671651336) (lf 57730333810761) (lf 57730333810761)) (node (lf 1949886) (lf 882802289357127728) (lf 1949886) (lf 1949886))) (node (node (lf 1187857) (lf 8053768203) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 5771886646) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855776895174) (lf 747674510937079820) (lf 130855776895174) (lf 130855776895174)) (lf 3227943)) (node (node (lf 48929945346057) (lf 109959216431128) (lf 48929945346057) (lf 48929945346057)) (node (lf 12617949332) (lf 131948912230464) (lf 12617949332) (lf 12617949332)) (node (lf 14832804045) (lf 81370840547348) (lf 14832804045) (lf 14832804045)) (lf 3211601)) (node (node (lf 2214846487) (lf 1053928082765594652) (lf 2214846487) (lf 2214846487)) (node (lf 11806208975238511067168) (lf 1053967665184194660) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1630363545428901930) (lf 7453250305681208459296) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 918828887084204072) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (node (lf 130857723322570) (lf 7969876233336327274528) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 79174032212100) (lf 1053941275965161483) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 94564845617196) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 882780300064096264) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 3187075) (lf 891817184522125368) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 1080989262411497483) (lf 2214731785) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 131948912050230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 882782497342423052) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3457321)) (node (node (lf 31337759285257) (lf 1080980466318344216) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930775) (lf 1080983764853276736) (lf 34638441930775) (lf 34638441930775)) (node (lf 12913148743045081579550) (lf 720658407509721110) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375445))) (node (node (node (lf 1138823) (lf 125353654517784) (lf 1138823) (lf 1138823)) (node (lf 10805829789) (lf 125351036895272) (lf 10805829789) (lf 10805829789)) (node (lf 117111747322053) (lf 7010429355525432049672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 90166933258276) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 102263642062906) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339370061833) (lf 1080958476622889004) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410416455883) (lf 6124985642184786214924) (lf 120410416455883) (lf 120410416455883)) (node (lf 3195149) (lf 6980091960) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 918820090991050776) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 981886979388473402) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 7969669061156398088212) (lf 121510330671253) (lf 121510330671253)) (lf 3375413)) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136281) (lf 981894675970048072) (lf 66524279136281) (lf 66524279136281)) (node (lf 1603338648727339044) (lf 855766396733685782) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 98959536488459) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 109958008471592) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 720650710928326664) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040943791) (lf 882796790993584166) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582794) (lf 128649974513675) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 1053941275965259828) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 7305586270103599759372) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3211543) (lf 108857960038470) (lf 3211543) (lf 3211543))) (node (node (lf 99516339626117) (lf 94566053412888) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672361) (lf 954873077803057216) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882073) (lf 747678905762365460) (lf 66526426882073) (lf 66526426882073)) (lf 3244351)) (node (node (lf 18143888236565) (lf 918820090991345692) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 1026932873280389196) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208337187768711561254) (lf 8781559988681230073878) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3408231))) (node (node (node (lf 73735) (lf 94567328645164) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 810742496698466348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 792708304966385672) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 93465468141610) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 981896878281670732) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 8634103146174271488052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 6125057699778824273932) (lf 6376005711) (lf 6376005711)) (lf 3440925)) (node (node (lf 86871553228934) (lf 5771886616) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557187619) (lf 116554004594752) (lf 3557187619) (lf 3557187619)) (node (lf 14765744330) (lf 7969876226739257507860) (lf 14765744330) (lf 14765744330)) (lf 3162443)) (node (node (lf 103914654638221) (lf 8634031075386093895708) (lf 103914654638221) (lf 103914654638221)) (node (lf 851282596235411612) (lf 125352379449430) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 57731139051561) (lf 909811792090693658) (lf 57731139051561) (lf 57731139051561)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 85770966892568) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 94566053412904) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 6124949611188743929864) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857655943338) (lf 747687701855387684) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 109960827576454) (lf 98964099989515) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339370061863) (lf 8855337969871575646252) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125705) (lf 891787499318853640) (lf 119310502125705) (lf 119310502125705)) (node (lf 3326211) (lf 107757508788280) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 8053899275) (lf 5436088337) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 112158239719478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 972854491232010252) (lf 5839151171) (lf 5839151171)) (lf 3309867)) (node (node (lf 48930482233353) (lf 131948912230424) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437260579666835947542) (lf 1080989262411497536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1802456) (lf 7969714098252183502870) (lf 1802456) (lf 1802456)) (lf 3490133))) (node (node (node (lf 1204363) (lf 8053260299) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 102262634922024) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 7969660047360073564168) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833871) (lf 882795692287361060) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000833945388945089052676) (lf 109955995140107) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 89464347826477860678582308) (lf 98964100005940) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129207314800843) (lf 7010429357724455305228) (lf 129207314800843) (lf 129207314800843)) (node (lf 3326221) (lf 891817186803892286) (lf 3326221) (lf 3326221))) (node (node (lf 84672462880915) (lf 85769960259608) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 1080966172667019322) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573102740) (lf 7305604288900155785236) (lf 990910679573102740) (lf 990910679573102740)) (lf 3506485)) (node (node (lf 102815008792731) (lf 7379508363183486566428) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638497305) (lf 981894677983346760) (lf 31339638497305) (lf 31339638497305)) (node (lf 130307497435301) (lf 82468741251094) (lf 130307497435301) (lf 130307497435301)) (lf 3244383))) (node (node (node (lf 4630814725) (lf 4295294987) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 116556286296104) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768226848774) (lf 6272631650169745866760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913457) (lf 972868784883171366) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 8053587975) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 900818887292551220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 5903651734897633214476) (lf 121509793849485) (lf 121509793849485)) (node (lf 3326231) (lf 108858631241798) (lf 3326231) (lf 3326231))) (node (node (lf 810733704834072708) (lf 918833285130780696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494582086001678942224) (lf 109958008471616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426767385) (lf 855765297222058004) (lf 66526426767385) (lf 66526426767385)) (lf 3178821)) (node (node (lf 1279039888305635348) (lf 1026906483658850332) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 116555078352980) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498665) (lf 720660606532976666) (lf 57731273498665) (lf 57731273498665)) (lf 3309929))) (node (node (node (lf 1122439) (lf 1053936877918584843) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 810742498980167724) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032761) (lf 882802288551723056) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302663) (lf 1080976068271767563) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1053941276905127988) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7305649320498383061004) (lf 7449731147) (lf 7449731147)) (lf 3178785)) (node (node (lf 13745439023113) (lf 128649974513688) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 1053958868151468096) (lf 1482805) (lf 1482805)) (node (lf 1810651) (lf 891794097059708948) (lf 1810651) (lf 1810651)) (lf 3375437)) (node (node (lf 8117288054694580748428) (lf 85769960734748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96111964126363120197550110) (lf 1026940568653824090) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500509225) (lf 84669375119386) (lf 66527500509225) (lf 66527500509225)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 98965375057944) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 900818886352863272) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 7231754255613330292744) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 7231889378995314442276) (lf 15906726061) (lf 15906726061))) (node (node (lf 221195) (lf 131948911968267) (lf 221195) (lf 221195)) (node (lf 57728185999399) (lf 954857684774584364) (lf 57728185999399) (lf 57728185999399)) (node (lf 118760746303624) (lf 74773770665992) (lf 118760746303624) (lf 118760746303624)) (node (lf 3383707) (lf 972886377069330488) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 128650914381835) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 1026940568519524406) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 855760900383555596) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 84628054252196339615170568) (lf 8053899288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 8053899328) (lf 31339772813353) (lf 31339772813353)) (node (lf 14765719712) (lf 747680005273993238) (lf 14765719712) (lf 14765719712)) (lf 3178841))) (node (node (node (lf 1597587) (lf 85771235622940) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 5771886632) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 675614714654539784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503521126143398363182) (lf 891802891542118436) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293082253) (lf 9328836672) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827026571307) (lf 837768494790950964) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478226456714) (lf 666609716033650700) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3260687) (lf 891820485338775620) (lf 3260687) (lf 3260687))) (node (node (lf 29139004497941) (lf 4295295000) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 954865383637680186) (lf 12819226791) (lf 12819226791)) (node (lf 12617969311018801217558) (lf 6272613642368306118676) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3424567)) (node (node (lf 120409073901723) (lf 8855247889082935050268) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023593) (lf 1080973869248725064) (lf 66524816023593) (lf 66524816023593)) (node (lf 129757741613220) (lf 1071939182068695062) (lf 129757741613220) (lf 129757741613220)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 9060532264) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 125351171489832) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263121064070) (lf 738665112659066888) (lf 113263121064070) (lf 113263121064070)) (node (lf 7583965233) (lf 7305766428382346068006) (lf 7583965233) (lf 7583965233))) (node (node (lf 385055) (lf 918844284475113544) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 918833288083767348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097464516) (lf 7010456379322219577356) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3522841)) (node (node (lf 7822230220957683957892) (lf 4295409688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409680) (lf 954875276826345536) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368585) (lf 81369229623316) (lf 14564368585) (lf 14564368585)) (lf 3342661)) (node (node (lf 88521223397525) (lf 85769960554524) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366643761306) (lf 981901275053113428) (lf 103366643761306) (lf 103366643761306)) (node (lf 66527500755017) (lf 6272631660065350516762) (lf 66527500755017) (lf 66527500755017)) (lf 3441003))) (node (node (node (lf 1122313) (lf 94567329103916) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 837764092986343468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 74772159856648) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810621) (lf 1071953475719856176) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 116557293224020) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 109955995140150) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 747674507715854348) (lf 13893198023) (lf 13893198023)) (lf 3326241)) (node (node (lf 31338296188951) (lf 109956934729752) (lf 31338296188951) (lf 31338296188951)) (node (lf 1387139475112755220) (lf 125351037157440) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1810645) (lf 81370840432660) (lf 1810645) (lf 1810645)) (lf 3490125)) (node (node (lf 8117414157133615890572) (lf 1026906485001322524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 1080983765390327898) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 891797395594592282) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 112159514787864) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 98964099989544) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853827) (lf 5534689829625983565832) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676941) (lf 792723701350400036) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 918836587893719098) (lf 1269899) (lf 1269899)) (node (lf 57727649128485) (lf 981879284820557868) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3260681) (lf 972888576092618808) (lf 3260681) (lf 3260681))) (node (node (lf 792721505079361672) (lf 810733698323546136) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243499) (lf 128650914381878) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 972854492306014220) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211569)) (node (node (lf 32437673631771) (lf 85768752398364) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558553) (lf 918844281992085576) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 747680008495218710) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 872488965) (lf 1026906486276390940) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 128649974513704) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 675614717875765256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192090799) (lf 792724797640802342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 125353654517824) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831861283) (lf 98961818386484) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195157) (lf 972885278631592004) (lf 3195157) (lf 3195157))) (node (node (lf 83417800140907063963435012) (lf 8053391384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 102262635282490) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882133) (lf 7969714097152671875092) (lf 66526426882133) (lf 66526426882133)) (lf 3440955)) (node (node (lf 8043618172539944263818) (lf 1053928081825644572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 8634031101774372962380) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 7969876227838769135638) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 9329115176) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 8053899304) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 747672311913824264) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124990128) (lf 891803991053746214) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 1080973869248479243) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 954862085102796852) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 6272613637970259607564) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3277083)) (node (node (lf 84022336846697872777953286) (lf 102262634922008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 131953275027600) (lf 112157031759936) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558297154224275530) (lf 1071938082557067284) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 86322065875085) (lf 8633995046589074866204) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1053958869091172436) (lf 12685107357) (lf 12685107357)) (node (lf 62129454227529) (lf 7305658335394219212826) (lf 62129454227529) (lf 62129454227529)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 918833289358835764) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668720124038) (lf 954857684640202796) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852041) (lf 7305793433487435923464) (lf 48933703852041) (lf 48933703852041)) (node (lf 991345) (lf 7453376415266868084784) (lf 991345) (lf 991345))) (node (node (lf 1140957193) (lf 1053962168901124186) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 119852807749686) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 765688906225369100) (lf 62127843418185) (lf 62127843418185)) (lf 3260711)) (node (node (lf 48932092846103) (lf 112158239719448) (lf 48932092846103) (lf 48932092846103)) (node (lf 12148048020) (lf 8053768256) (lf 12148048020) (lf 12148048020)) (node (lf 14832803997) (lf 5903651740395191353366) (lf 14832803997) (lf 14832803997)) (lf 3244369)) (node (node (lf 4228128799) (lf 1080949680529866780) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1080989262948466788) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 855771894291824672) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p28369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d225cc0a309710a06039828084ff01cc13f428380e60a0a16bc0a105ad0b3e05082ce85a3028416842d381420b4a16ac0a105a905ae038816a811f01bc04740c3813a030a060c09d0181031e04e80c682d301c40b4416780e2059a045c06f011506f604f81bc8377027c0dd41c1813e070222ac07508a9115e03a845688a701d42294efd88163bf2777c0551ddd3bd602b8ef4850b01cc1424fe9860619e234ec69d0fea1bcc110473980e21ce27f3c18f04413e7e7cf807c9fcb084437fc0710dfd3f8e30a86789fc31cb438bc7e70e2d3de60848f789fbf184433141ef8c3e19e20b2c071042205920f6c1ef0cee07b269ecd3d0392071c65a4d3d99ca072c69e4fcf80e208447e7473980a21ce27eec62309ad116603a84588e8f1b243a343d587ba0f527edc63b0cf91db63a4876c8db3201436c4fd9806e10f27ebc68304453f5610880fa8e1700e421e42c58e160b1276fc0a11dbd1ade03780550115037635b80dc9e9f01440378f4e9fa7015477c4f0d80aa3c32043c02b0046021a7e8c0711f9f059c01087388123015c0484fcd8ca6140a7e5c3f7043d3f263ac86988d23019c04d86911f593f1e2e18fc58fd61f1a7e1c21b0b2509e613c80dc9e870c747a14fc18eb61da640387689f7f028419480fa896f028c25b46b180ce037435888050d320204003826a9f7b0d5407d4f6781ba3d9c0b044bb814612ea7ddc6530a0d3ee6039832b01f53ede23a85009f6b081404b8fb48e030e2c3804fb5824e0e2c7be4fb381ce0d7a7d8c03f01611c367bf870c9f5b138c03384051f593ebe0338fad88d21132345c10909e216fc34546b581ba1ad47bf80808d771aec06e4fab80ce05d40b04fa99efe1dfa345c2ab08de019c3454f9782ea3e5a7d3c6b101b909ae13582768fd720243f5866a9edb019c145804300f93d963f086f504413d361fb83508e03019c7b287b30e0209d400a80071e993d9603386a10d9a3db213ccf6504f13d4e00d80dd1ea61a22387c7b30e1d1d4e3fa87528ec71d243b14fa59e6a3e127d1c23704c11ace35980dc9eab0efc06e8f55034d3ba606e85071dd21ac27d0c32f0cb53e7e7c0821e9f3b019c07f80ad00fe3e6e7bf86a885830efc160427d80e609f27ccc09905811cf6404873c9f2f019c08381fd043e057c36486f29f2b01bc02987389f271e143a486ae8d5b1c3c3d986ac9f23045c17d83569f1f274c34089fc9eeb027408b82fb1ee91a3634687849f1b1cb4383c7e70e0d09f6195827c8f4320243d04f8b8d921c323fdc7fd0ff51ae635c80dc8f1320243c44f8986ca0dca7c3c36507893e161b283709e7b045479e46fb82261bea7bdc3651ef53e0e161870b81ba3d4c3854709900a1c2237ec7f50df93e063798f7f8fea1a727bcc06b05223de27bec06901ba3d9c0b14f7b86e23ccc1e2473b90161cea38fc70b0e3e0d3a7bcc04100f91a9e40386a69e833d041a74f778b4e3d263358f490f713dd602d80c09ee3201c3854f659eca1bf27b0c06b1ee11bee04e805101811a463b1868d81ba1a4435d46878df61c04343868d0d321d847b0475d8d6a0372345c0dd0d621ad4343868b0d321d747b0cf6101013dce3fa875c9ee308cc13b4f6f83c208aa7b6c07d000a057a38fc8070e3d3dae02980869ed3014c0444f639ec60372364c7f50d913d9e3648f658fea1ad27b1c6b71e02057a391c68d0e453d86004844c9e7b02740f08f3c8d8b20143624f5f80d2010c08381751ebb01f479fc0dd1e7e1a6236fc7e10dbd3d6e101815e9eb3201437d46db900e1b6a3acc8050eb13d5e3bd85009eab1b6c7a9c8070d6506fe04f81be9ea3038c1ab4f4f8226021a37fc12902c91b2e36587e10dfd3d360af807d1e971b1440286988de31bc435fc8070d7d3d2640587e89e8f1a3438047d590121f52135c70101ba1a3435c426384c6008c1354f45892202320e1c09f03853d0e1198274838704b40e14f4181ba1c7479fc8050d613cf602c80c09e7701cc19b827d846a09f2046c06f01193ce6012803904c11ce608c80868d2b1a5439c4f339e661cea79bc1a3039d3cd63fc872990121ca2399c80b0e653cce40587269e63142c28f4f2f8ae619e2796c15d071d1fb63f6866a8f3f1b9c3c5c7fd0f151b563cf880b0dc51a4e34986d49e5701ec63a46978d2e1e7c2af47438f4e1edc3a14f298f0e3c9e405879e9e4b04741ab4f238cd61e8c3fe87ec8f27202c3c94f218dce1cae3fe872a8173160405c822903e53c7e19982ce9e3b0cc41684f1b8a16145420c801b0e9e20143424f198a12147278bc021006e10da78ac23707ad3c4e1e983d71e23028411b833305a13c3e11b82f3059d3c36037811b010d3b9e2058ee69e17028c27b840b097532367858c9508ce3232785cf03192e11ac6454f09869e3c1e37d88050e393c161ee83d69e0711f42328c90811301bc08c80889e031f843654eff87b60dea77ec07509ee114a77dc57909b53be608c8ef780de021a77ac11900de124404447ab900a1eaa779c12902a13bc62bc84de9ddf01bc08d808a9ddb1404775c7591dd320143bd4ee7814613dc2594ee584be095c01d4ee38b020f9433c4ee18b0219e276fc33505a53b763fc87bb90121eea76dc6231db315e433c4ed7893a158a76ac36907d60f0a142c23906620a12514c3a1076e28a2242c4450909) (ReplayFast.packedGroup 6 0x43e60938f66a1ef026c27687b6a1eb0aac1538e52a1e70c8c106875ca1e312fc2628d14a1df045c17780c4a1db085c1e781baa1d70474874c21301f5439e27d8456a1cb0ca41758f9b846e0b3a637c2131f350a9e1538c6f052a390a871cd11008e3572153c2a9051e0a9c62f50e18bc617745db4bb38ba2175c2e58bb2a1bf166c2d550dd898212fc65850db8cfe2e6286cc6831809435e3418bf6a1ab19fc5c350d38f161f5a825d04b0895434665c817d193d433e08a8cb68e3f17dc38f50cd8aba127a865c05f02a93e6e19683f4815b3e6c0564ff9809a3fe2864c0a1066603ea863c6150c11431609181271941430e344869a9ecf01a47b3470d8e1a3e62860c2331f3142fe05d830ca17b0c5411882db058542ee27985bb089942e607c80e704fe008c04543518ca60d4285bc215216b04b40b350b3842e0f3c19983f4a1630f3c78f430186020d8608b80c486b30d840728358a15f160405f81f6a15b16642d34f778b323dda855c5770cf105662bb852882a705640108152a1530cd478750a78c2219e2852c6210cf1428e1ba86670b55428630c8662887f09542d94435886a009421f509f8e620dc284ec5710a55426e3c487bb0b4a199428e5099885614ba84bc7d30e21425621785b6a1273ccc7c4509185963c12847c78b0e7d42362b984ab0acd422e2ba9089836a15a2843c7510ef93ef61a98fbca10b0f7433c50838cfa42063218641044e164a83fc64301f5089e114822701f541f608e822aa0f71bb4487cfc303a1230e4878681118541e61a482e4a0ef04f40e950758e360b9a839c3cb0cf11b8e39d86e2a0e30b2c304506f86ca0f1a836c33520d708dc16850698136026483347fb8ff61f5a833c59b0bfd41962858562a0c701ac3b08f731e8e1d74008827689df026c27787b6a0c3027408a80faa0bf0084130505d8cea19dc26b505b880e122c2294fc59f8a171282cc05d0185415e25b84bb08123bc282ac6a70eb5414e202846f20a311347e4808087df0c641fb83eea09f011408482ab08f60202826c57b03ed412e7e4807ea09301440615047825a0592822c62309b93e7e1fb81ff1f3d057e104838b02bd410e095820f03ae06ea820c26307c60df4131503f820a012c26280b09da3184c306471f85b608c438f4ec38a66058a760cec309ce13c47604ec39da21394761503d8afe19e281dc2ff0cf140e6196835c858b026418f82c50d7600643b1844a9eab026418f8f54a06f0f8c1bd42c581320c7c1df82c4a06b15e426b50338716048c7a186cb02bd40c60aa857f03e540be3ef87a30abd40b6247808aa0571a64814c4e70f6d409e0178166a04b00fc23a84c500fe408e7cd80aea0431e14283501f8c2a183280ec69d1ed9406e0108ef6a033007c77b50178c22405631d860aa0270cbc1ab4fd580e23f52808c0f50455403e190875ca01b1004225500b8d3a01f27adc3891eb5402613b80190899401e35f8140a00b072411050038f62162a356c03f01fe1ab21e1c3650785400626280ae9fff14247f64ffd880e10da784c3170b7a193c78482769ff714d40b147458e8a19aa7fcc51b02813fde20384589feb15f433c4ff39efe02027f8c4fb1fdf101c2294fed8d1e1c9a7f5c5bf1fd310042264fb7875a254a185c4fb01f50c1e1858675060d1c7e18a871f05850c0e02d81150606079c0604fb5806a0df41344fb1877a0fd27b2c0ad1eca1aaa7d7c6950cd53eae203843a9f4f185c18646ad815a1ab41614f9d83ce07a433c4f6b8cf20c1602d830509aa03127afc3051fd13d3610387b69e371ccc3934f0380a63bda405c1751eb509ae035826a84f301ac13c48098a263c6a345c3170d151a4627586908d0f01b4343480783fa3d7a160c099058120160858fb68ffb139c28347f586323d323f9c3231f691fc604a8f9c8fdb07f47d547e789ca3eba3f2c0951f611f8e23f8f028103019c040407d80ce01f2041c067010501fe033807e810b019c04241a7812e069a13ac06b04e902c604a80b0816b025405a42c381320b0a0d4c097035106ae04b81aa889b01b422640ad812a02b2250c09b0941112e036844a88a301b4228444f80da113a13dc06b04f509de035827682c701a40b1416180d205820afc06902bd127e04d849e8947026c25140af812a02ba059c0950165129604d84a48fc301c47b547df8ffa1fb23cac7fd0f291cde3fe87368da71ff436947bd8ffa1ef23b8c8090ee11c4e40487128dcb202437247cd8fea1f323ccc7f50f311b063fa86c08f6f20147d34685900a1a123b3c8050fbd1d3640287668e8b1d343a247318e9a1cc238dc74d0e351bb63a686ec8daf1d3436b47a78f6e1e9a3c7c7b70f1d1dde3db87768dd71edc37547d98fce1f623e4c7e70f911dd63f387748ecb1f9c3b247bf8fce1efa347c80b0d1d1f4e40587d28f8b202c3e247498e921f923e8c7490fa11ed63a487b48f3b1d243ce47858e921e123abc7490ead1ece3d987e28f9f1ecc3e746f98f661be23d8c7e10f611e6e3f0879a8deb1f8437a4689900e1a223a8c8070ea119ae3f9866a8fdf1fc433547e98fde19aa347c7e90cd5006e347801a8d131a2400d46858d0a006a7cfc10700ce3e7a7a1c06b1e853d6e09380691eb53c760508f1c9e3f028478f4f0f81423c3a259c0a30965032604e80c8818b027406244b58146)) (q (ReplayFast.packedGroup 6 0x39aa68dc46b038a322c23a84811ada073403a8d1b1926038400e80c30182188c07780291e5e06f26bec07500520c5c191831d1cf243b47314d6d838e07140c0810700ea0384039807100ca007466c8ddf1b0a37c406181fd09a6133426a8df31ada026c2718de31ef20c5c79f4c938cee164a645c07500de31d2614c1cd020202ba235cc2908d601d40378c9318fe322c2398c90992701bc6498d6b1911324e230845d192535de2398c8a9ad7119c8d04c3382ea402a614cc3308f611d461480751d9135a617080b0986730a42358075185b3adc7594c2988de11a4231846b1d79214e2c387b50d9d11ae614846b08b600b400e8d69185a10dc292885308d235da429c06f08b600b400e84370a4a01c460f8c330a6a23ec2f78852985b30a422d8d7d1ad235ac6168d7788de35da616c06f1859400e801875e9adb03c4070903b06ad35ae6b4806f08d2119c619468d8d1a14126b4c07500de35ac6b68d689ec3076c1154d6b9852116c6b54ebb85763b526b5c5251d7535863c8873106ed32766128d5308d2355a615c6cf0f6a162a614c58f08b600b4014801d0af215ec2bb84371852054464e4c29805200740a8807500de30a461584791ac130a6236845f1851327603a806f185e35ac2318d669863042414883170f6e3d9c34c800500f911ae618846b1d8a3272766c23304d53b2e88f85ac9d8b11b423784691da532766188c9d08d53ad618e8f60993b01d476584831d9d3266104870088d730c42354c8f8c3a19e2643c28722d511ae0378075191e32642358c9c986330c422d807500de00b400e8eb5191e32742308c869afb14947624c879afa321a762d19f0a4a3b12649c06f192d306e64984c318353ad675a846308f601d47674eb59d6a30c275bc4811d6d3b16016801d0876187c21b4d7d8a4a35f275dc02d003a35f275ac45b005a00a400e8eb50a4a10ec21b815502a2187c7704eb580ea3aec2348eb49afb10ec21b861f233d35be6b7847f09023b326b7cec509063b226b6cc2b090235ba618cc3100ea35b2618cc3108de35f2618c06f186146862308c82a33f00a400e81551dc20542700c3230e01374e241846d1d3136a62378ea499c736a40ba8e0099b333646e981cb19c533660e681c719b14676016801d0c36186421c519b81e600b48cb50f9880a127a620c20321f130861248f8498133024605cc23180e07246104c099812302c0e58c40981307340e38c08a33309342d651978c36184425a51959d1631d28c9c26f1b2d464603a806f18ea119c63d50518032001c8284e0b8902382a8c7c6190b6146362cc85a49d1711a423a8e8aa2f701c4037917aa3173db434c82730f6d46267f68370a30f427c856518586c609247bb51838ea210628bfcc3502fe311a8bdcd2122f645fc612918182ee307a8bfc07100de060c8bec16d186d45ee0388d2100de30d46118171188d34e6014801d02a20f8c0aa4d219a4206340ba81811a4534868bd8d3902f634828bdc16f030e361a0b1c27b0d96058a857c3e5215d45e603a807308de0a6472f4ee187c63b828bbc13b1f121cbc3c79116a2eb0a441458e1aa2e7096c1bd517180ea01bc63a828b1c4545be77b802304fd45b634f875f08d2112c004807e87df07fc1f7516b862e09aa343c68704ed45a6200845f0895459e117832504ed3fce2808ff30efd455602891549e8b015c7a2516589f6114a48fc92f12460eb448f5163899a458620484b2a2bf0304062915d87be3b828adc55d03554566101812702c5455e034820b0d714556089808aa2a70ed41d58a1e95b3089c8a449b38fb21e924c1c7d30e4d254624d85f88b431c9c398868f10061684338492b92a2260c495813b13c5260e09b813d130525464a889b302722b628a8c27f006203ea36ac6d503a144f6055913ca29f014c046514d882a452e2cd85a4a29315ec2c951478826178c2d2514584264322854ced12152181a8a1c7770f814506314859d0bf144fe1f28623017e0c32216c421085a00ea89ec1d50f3e14827ecc0211fb144ee123834305d144e60ae8db49f8b18a42ce8fc4a26f0e941378e52a26b166c2d3909fa13e1f0a710c09d0142188412d830e9c23399c68882dd1ce936f609c9116999738846ca83891c2133166de8ccb097e33126dec4c1098636f2899c31d0f6d44c62028f529a6f15e469b512f8c4e19f280ac611202933060558cc0a25b105c895c7ef22531e3c28e51278c3219e2892c26f1bb534b669c8d2d039232b269bc61b1a6d448e2ab8528a243169c88fc7bf0e5944761b1813706e5446e1b18372a03318dc3d986b899af037c80c4cc1998233441c58cd69a6f028c04e84da9a57166c2d34881814234ac44081c9039634da440cd2b013a028465481c719bd20ee2f085a6904312742af456d8146027c2b8856c902f20ec4408817027a2082440c139026e220241dc811106604ec41d51198146027c2b7856aa22f14242a0851ea22b166c15d9113893a17fa888c51f221f0dcc886c7310f2140c604e802f003e027c81881eca217143476b502781d2409a884c2bb078e17ec3ec8740a20f1efc2d25105848e42b2695c09d0142027c6698dcd039a34aa829c4eb20a5405605180a12029440e39e8734a2031a0441b4deb8c76197a687cd591bd6072c68750ff80ba031287ec099062a1ae287dc23504fd) (ReplayFast.packedGroup 6 0x2214430887310b21ba43a087a510fa229446d8841110e24042b1850d11f1236e04b8095121d22ce25a888b881214b2430c86101a6025404c85fd0cae221430c8263108a33a2436c023004a0b4407c84b490c317f432b888501a6218419a83290cc121866fa86190ca212f404a82d1007208dc25a84f909ee21146778cf319ce170446140d38bfa195c3398861111621a44598651097a19cc04b809b21fe031c062805901a621cc42c87410f4a21f445288c71202419429688f481a7194430c84bd018a016402d8051018e0714065800301a6025c04d809911b6378470c8c651a9607644368dfd0302402a46dc4bd018a016402d80510046031c6fa82d106660ca442281c5012e026c6ec8e1d18aa35147098e2b03b20a4475b8df8918f06d42b548b38ca219cc04d80950132188430e8f5f05ee241c70c90690fb61ddc26485a31cd921862fe86570ce62184445c1150b25218632884bd012e026444280c7018a008c012805b097212d407c82d1110e218443988a510b20d943a083c6910f19cc84448618ce6025c04c8619108a21846eb4845908a21b6124824310d92216434865101360254310861d120e41a43ed886f8eee132420b841311ea21bc46f48698ca2026c04a8099122621a430c8905049a0b9c38c87770992105c20988f310de236a43ec097013241ba437c673108d215607280e705a200e425a484590aa09344224859812a026438b82e704862162434c9130c3a21ba430c1d90b25214612682e6908f155c2c746578d0619fc46946518ca2186430f88ef0d0622ca328c651012a026447486230c3618544368907120a195c172834710a9195e04d87110fa63db2328c0950132194432b88470c361854489887320d2093483a87dc908f195c04a809911de21a4308824d11d60b9c84b90688caf187431188ee8ca3194442386170c4623ac834859b0fae1ef432b88508ca3026404a824d05ce1c443e990690d061942423c8690c2a21bc834859b0fae1ef432b8844907704ec88b4657849220ea328c8c70c2a22ca2fec84711163dbc2fe887d0c4619422fecf6f108e222c2fe8885013602547bc84c70ede1f4c83488870c2e1946430834910f117f6423888b1ede026c04a86130c3e221c43e85fd0fb61ddc32b84c68bfb211c4458f6f0136026432885fc9ef33dbc42386571115211e30888870c32221483487db0eee026c04a861b10fa132430e886101321f7438d88470b460b9a423c61d10c218644428611110e41a43eb87bd0b36169c12388469edf025404c8f7911161874308861910c2221c4428f6f20d13de633f888e9edf1f7438d82e49edb45044614f6b87b60f4278ec5cf22090cae19582828e0b1eec3824f0f806a00841334ecf846a0a02763c6130b653b167a5807e9d6f06040208f9e9d670f6c1e94eaf89f20cd430286488d0f41443434ead882e437a60fc5770a55062e0c58c1e8bdb04742ca45df8bbe17b26b7c4691859291e6b785d10bd6291a6b7ca4b0baa2ee2646cd6f19193a2e08d835e9d070f5c1758f129cf339e455c83b312c139e61d683b912991f8e6b78c970fc6326a6b7cec51add17b62f685e914b539ae2e485df0bba2ee25d9cbb517662ec2056c03f0159398e08990489cbf014c7794e37846e0992705c56f0ad1382620184bf093d37d611c8f1c815b03fc056807c9be7084408a8f6e9be3013c23985a30835378e1f091729bbf185425486069b830474115835706be323e2bd83e5191d369616583089b3735346128f0d1a81361618c81110caa3ba26bec2ef1adb01740604d27985e05ec6934d1b8efe140268cc08f011a039c64cc02508a5322e0ec80c2990f142c28e4823845e321a407c23b0b590f261e48f0e901b09842db470d812a026c67d458388c63af2032c06f00ca464463b406580ca11bc2348ea288d7082c29a8160844b427421b406588d6322c112870d01e203bc070807500e60194407816f0246203464c822b038a34642408e5f1d023b1c18b81091ef2082c34c86c50db21edc0b0858307ea06a441181b51be934660b7807500e601947308ec91d063b3c18b810b1ef2082c8154c99901e01d40398d191cc23b247418eaf062e042c1488c989a3301d4039848122f2397c7408ead062e042464c480f80ea01c46e084811b851c36386845b00ea203c616cc2d08ea11ec764480f81e20384016801d233a0d74311862108711c3603a8d6f0b1a03c407780e1045619e41f28f24844b322c11280751c1201d4705422588d6322c03a807300e2041c0c0870d101e34640fe8d9b1b4a3de434f86f507f6089268ccc8b08d6041c020807500e601c468c8e5f1b823a041488c329a33322c2358181020e01d4039848104421bcc7bf8d191ef2398268cc0751d05203e3868c931916041c235804100ea04c4070807300e2203c68c8e491b563a2c0fe8c330af641347b591709a33203c3868c8b08d604c403880751b82048c0c081070082116c07880e1005a00741ab90af1d9211ec8bc8eb300fa10dc34d8517200d203e3868c8b08d60604407470d991611ac0c0810701de038403a807300e200a400e81c5039a071c68d8e5f1b8234646fa81fd018206ec16c83bd1ada3dd41778e371cd63db4117831d0e1935b601480ef03760ef403880751b8201cc72f8e811afa3de414887010d323ab438490ed2182))) (q (q (ReplayFast.packedGroup 6 0x215630d919b0c3a19d4051867d07a213e4321885501f542be8a18a6ea13f0ad483350758f9e1d82839d0af0f812efe0db8568934f269c83a8bbe9fff04f45468a8714e22a046eb859d06c63ffa5dfc573177e190c3318f250b2540461b18fed1bb13e8629d858e9a3b16745ecc3630d1d2efe33e90730ad1278e2c989e304552c461d3894a95332ba42e68aec93eb0d8c1b849e7a23e0dda4f2cfa10cc5278e08e8662937f04748088356924b04ec49249bd827a0ddc68e872f081a1bac26f80a503a926a6887883a8daf05743c886d70329269e83a908b137e26a44fa89a713ce27944de89c913c626c4126859d14d61cb43df85a70b9627aa4fad075137e26a44fa909f15322efc5888bd916de09340558a6b0e5a1c5c87a82e8a13f126c84f8b6b14fe2bec1268363217e1cb41b883971469427e24d868117b62a6c12690bf0e5a2c4c535c363072a0dc24fcc363072a09341b849f5a0ea26fc4d489df957a1a0456f49bf901a45ca4d4d075211629ac89b915b13be26a44fc89bf13ea274c20b824d0b320d8c1ca909f0b55456e24d908b22b645b42cd90bf138227bc1b185090fd145b684589f6a2b71a044e789a5138f271c8b689baa26f422c539c9ad0d0226e2535d07514d629cc24d912117fa2f2c20b8aa50156456a890d1210d022d84544856f2247105c0559136a2431a045c64a73a0ea29ac09e849b2242448c5398b65082e42fc396878d0a4219a42848375049a2a02539c49b2322105c85f872d0f1a1484334850906e60dd41ca824d14e542fe2cd87d9217d46462cd9179952a09348bacb0f06c60e541b887270d1e14245e15123893641d45359121178e2a8456ac0ab027a448c58d911b0ade2b52890c13d0d0215bc573859b20ee105c89b80ab150e29c42e58dd7223e452a83bcb5f15f229f42e58dd7049a4482573c13d16022a145ae8dd701562b5639786eb20ed29ae24d91750ee72b545358ae715d6105c055859909921dcc3de85a50b962bba8bac49b22862ba42cd8ad7082e29bc05584c90ede1f4c85f51438d022aec5618a65158a02ac20b85cb0992450c8a55173a1d612d28b8c05b019142fe85f85f8a2db09341b1839b213e3ab28b5c36307360dc28adc56f226d454e284851ea26f13243bc86ed20ef41dc0ce8568a2472c6c1ca8b90901b00e4012880ca1d703e407390eaa20b02ac26450f5867a198a879c4f901f543ae1ab81b0901b102440650e180b6030a860c7c10f861cc43c790c106e9352e1d68d4aa1a715bc33c4c8d991a2742860c6690a4142fe313865aa15f1e3c29150a9872e290a84ec5bd071942261f4867ca0eb15bc842504d837215a2824c249215940ee20b8f18a04b102c27b84b49ad7124c02b8496805700ac6b580f320660f741f990250cb540ce1ee83d0a05708ac2c95025814613e419d8fbd217e03ea805c5ef0bae295a803c2ed0cbd2b462ee85e315a1222e051803b029e222a800c7d70f7a452a7f9c12b029d3ca64718899072a0192015c02b1fe63ca23a1c743078d3fce1ee8ed89fcf2bbc3408ac69f6b1f648334f9f804a099a7bcd10d0a393dbe1d6839b16013db609883729ecb1a045cc40f3805a03cc25d4f558f1e1f02794ceb70cfa0ccc16b803909763c8e07b83f49d6f13e419a8eb69e1310242d84ec3866a19f275bc2d7007212ea736c215025a06f268ac3630b3a3c8a678c7f90e521e241b986690a3d33a6869851e991b09bc1c847e3991a1f8a253c50b20ca3ca428e431187520eb453041b189f2197a015c0a3094e33a40d88e6d005633c41998ad8805700ac07882d6836337e405184a71cda02fc1f281b106220b5c1948d14862300ac11b8fbd062139b62b990889c5716743a24e21888a170a70ec59d0d1d38663ef87d70bfd33a66748df89c2703948084e098ab2163a6fcc5730ad137661ca911a9baf0e6c88d4da58fbe1f5a674c4a7014635ac6778ce90ae6129c051867d066a0b5c2c9802b1afb083c07d4d6b8ae642126b4c73d1da9352e1cd8b049a8b0e6c1d983b1126934766b085229a2b0cd432e4cf384720cc416b4cf19d5e19f2677c0e501c60b5c01a81ba99d30ccc8768217005203ea673c5c9230d30ce0838c3298ab042c7f94c2980ee43d2489c1011ec9243e1028f54920f04a47da4905821645b2480c119011d23e62ec913686a304441a848f580d643ca479c1071fcd23be273858a91d7082481948e985263c22348c10b0d21237e30b8da4809301246b448db852a45d2463c46f1ad5229633a90a8912f081c8ad48858772454a439c20b1d8521be2e590e090db04148004869865a43aa430c61b0cc52166082902485830c7c16047fd821e1ff23fac10d0fe91fc601f87f0908b15dc89148418aea231a3f2c57121111e962718e088e83045c6be4719808e30a2386c5c92159195e07f87e48ca3184c30343c986660f222fec3e11c410b9e30184d105ee215443680c481a7034c30886570c26241c2fe8651012a026c04c861710e60934173886f0e31034e32b85fd012e026c04a809910d2034c3d28d0119b621044228df510e61c3442c874110fa22941e78d15112e42dc1c58cc8908b025404c809b1a02194431082f5120e33c483487db0eee13242d18d1c9083034c3d280950136187430c85fd1082098c67848418c32187442247a58bfa195c33980970136) (ReplayFast.packedGroup 6 0x168c338518986c60e6c8c451af8ff245e63dd87891a5645e428f51ad8c3645728d5c3a1073e2622886d10d0a41448689090de8fdf0d8c3f751a986c60e644d4511f8f1e321a7f6d11f21bd3d567aa90de96b32be45ac8abb0a1a0d8c7f691288d2f1a5c3dc51a781ba1ec42c351a58f12445a7ffc3df006a3ffa8d1c24d06c614347f68a6aa3431a3c3dc8d2aa33f0d8c7f6519d82760dca8cdc50d14330d8c3ef4a11a16e05a401a87da926724cc508815d14314646126834305c545e6098823b070133a667491758b3617ea8b9c71b0f8545b653987eaa2bf093489a515b8e521b428a6c59d0c52450e13785c4a26f41944d985f8861701d4185512d8a423d548a550ad8b9a42b2894c96314fa2be41cc909f849a27d200dc7b50035129e24e8417190e129c3c6819d0fb2427c1eb51239506091c51c51219e4e1ee2888c4170269443e1b1850b2221237603288dca1eb126c20684d6a1d71afc3ad50779e4e41da85fc14704be0e02573c36304862b9a857d07b00ba07d24d4c13b135142a6320865aa13b08dc68a509b8c3216e283dc1f103ea045406250778a163b5a588d07707422c4283bca11076e2aa273cce7915a640ae4be83ab16a92526717894912960e844aa4e33813e00c43ed4e2f9a8a38cc7174fff83661f6a7b6c09f013a07d276ec0f901ce0d6a719c3ad072a0eac4ad4e2fa1522c226c9c34b1611345619482d0999710bc56dc409096929ce3348f6d0a59279e121837093c7187c8ae488b881212e2060c05901811e9e30e908481e72ff45cd8aa51776300458f824d0b9a29ac88f90ac805b19cc32d402b805600b407985770b261e9c25c8039006e0094204888b0a5a0f7c0eb86790c3a1f6a4efc15d1b251f7601b8025029d10c602c8117018102f62be80bd0862137a3edc3d707a60ccc16847a78afa186c8ae90850afa186c2c98adb0eef03dc3d347738fba1f6c37687770ee526c676e8670805b00ac3f28571209a15a40db802d0c36278a406c9e721bd00b63d384b5007200b4012888a8f4f039c8154773815613240e9840d026214b2382c57100c6017c29640d38c322032015c0d300562f7c01580d30cd71a045b7455f8e0a0aba015c0d30ee6277c5398b731362034c57d836316da16741cd877316d6172c2af802b138d157e5b4849b096e13e433e83e916ce14343f7866b0d1e1e9c34a87f70abe0e3c299867094e71dcc4d889df01a61dcc24d868117ae2f6c5898bd30b360d8c1ca850d0fde19ac3ef87a70e621f5c2b1837120ce067412682b51e0a2a6a4efc9df01a71dcc4d880d31996186c01585790b26163c10d853b0cf20f7c7f38a7317362a245c689d31a963452539c681163e2a945fe8a7313f9345612689bc9997034c3b984b7097203e407b8039006e332c1688f8f0b1e14ec7f38d150d02352c5448b8d17262e14582824d0b32142c6cac363231134565f58c01163e2ff45e585090b320d8c8964ccb896e03dc25c803702ce03e401c827f0812009430e908504ce15ec0ab8fe71a2a2e3451f8b0516c209246654d158d020c445fe8bcb13fa105c09e8d5081a71dcc06989b18c3226c41ee802b210a12dc25c857b01ee06c401b8409037a3a0c2db40d38ee6034c30d85790056164c8758ada94e709341ca89bc826b04d48a5478b882a453409ad1290f81034e3b98f0b093612dc25c80f901ce03dc27084f9007200dc012840902ce3654062826905a229cc7c785930b1e14ec875867501a60f5c0ce81bd03ae04d468a878b1c5e2e223c5d065094e1e8c20b878b16b220ec4b14e2f97062a0c5ad85cb049a105c7194d1597162e0468a8b00826b1a047ff8e2f082e04d4253824d153d3ffe5f88bfb163634562858d1520c93e3e33b857b037a0f5a71ac50b1c6314245f24e2f8b361a048bc4a7394e619cc33a858f07ae14ec0ce8e310d0238ba718cae915ca33b456b4a7381ee38b40de83d70cee163c29d8a730d02450c4d64e2f95862b046768aba9c5b0f7c70bc57b0cf136563b984b709f2187432d49b18c3226c26a1c24d04922812015c61b005533b620b84a6826b350c70b8e311c5a33b46ca8e2f1c6a04d409d8321020a082c29a8f669997105c6654bbf8276147a573c39706e12b6e25d9057004a04548af4a7395d22b9456b850b14e52b5620b909a94e7105c85f878d0a3926d60128ef69363203487584ba934f039c07c8356910f15e42c747738936269c30e86190c361dcc4438a73136a26c44e389ea94e72b6c4e38bde936b277c4e38bdd16262f0454d8bdb16e6167412680ab14d626d439649c78d0229fc5b58b6d15f609342e583630736461a4dac7170fb20ba42fc833d0c4e198242accb30ef314d465d4773934e186c30c861d0ce6126c44387790ee63e3c8908bcb17fa448c55247738ee626d23bcc9a70c36221c30c877910aa29cc4e389f713c227044eb824d1d5a447c53549c78d02271c4e74a738c3a29cc44389aa94e718743408887134921564438a728ef3269c3398bbf10aa0fa430d86190c3a126c3bc8fff15ce2b542cd824d224645d45b24ad595aa2f1a573c13d0d022b9c2cd912320ed3ffe09e8fff15422a5453a8aa3151a166c20b83631bb20e5439687270f7e1f64399914b213a17e27ffc6811ffd1de630d86190c3a19cc857914315ae2ba40558417099215a43bc819d20f5)) (q (ReplayFast.packedGroup 6 0x1a045a44943928614fc2a6894492872a5c2a3894296af14ec27e4b0b97a626242a28ba495a325f429e899095072a6c54e8541128d285e2bd8fa1017128463418b7e91c73b2c1b8479592b60ebc515413596922bdc0ae896081e705746d640b994221e5409a80b9235a1f947ff80f311c647240b38d451b621a04547802b1506285c74f4a8f960a25bc0ae8b7a942f166c24e8b58942304d42ab8795017246b40798d4514221a0433887f90f761ca48948a1716a22a242099198942f166c8a38a1695072d6c5414a1794f62d5c57b4a11826a155c07985e3126717943408a308f2b04d405c80f311c63ffc8e481670f2a2c447528b111b62179449947958aae2c443ca86710ff21eec3408fe722162ae446ec59b228d1e562f185e5142d02e627e80f3029203cc09a85570fca02e446e867f0d022df45c38b07151614343ca48dd8b36178c2ee88dd17522eb45a991a3161502e64718fe7026a02e42bd80f30aae238c5688b110ce21fe43dd914b081a14b205cc57b07be02e48cf48dd8bc6177454740b981e602e40a4c67f1ec902e61ef8135142203cc29281490aae071486d8d4511ba21bc7488db50ce21fe43dd87d51a5641a4027824d049202e40eb8e0503fa30cc0468c7a817301a48e483df07a60f5c05c8def07e219ec864835d04063aac2708e75236a3a8a46ec67f11b9436e07988e3162204d42ab88e301e62b440a486710ff21eec695823b238a436a719c2b51c65436e1ef8a111b6a155c1e983d701720fc46fa808b06ba24cc72988db18f5420e17080aca003194c3464f29a2423b5a719c49b0bfd3896551824d15d92e161268249141d03ce07984fd8af6163a079c13501e6238c2ab8f2907be38cc27e857b210513f61ef8e33026a03cc2ab88e31e522e148a483f10aae15ec113867b005613f42968d4b880e11525c2c5571e5245241f883df1c66075c113867b0fb600ac27e803908a913662cd85f881e70f7c2bd81350cf21894471888509b2436c1e983d1056a37d407981f709aa13448e140f3910a155c1ac82630af608a4047867d170a189c6a5852d01e645d420687d720021cac7358e24a1b70fc48a48283026a155c471888506b2098c114808f170a352c341917289b30f7c26c91c507a5136609a8557229e14941ac88e304c60f7c2bd86790c4a0fc48a481d703c20f5c26c82b5093603cc83387d70e56436c1418d4b1709436e3418e25a3722a9a079c0f315dd352e6a18aca970b314c7078e1b1c4e389424088db0caa2922563c5cd1805238e09a83df0cd7052c1be406580ca238a2d0c7f90ce1129e285850917c50e4e0ae8db0826b436c1c9908b026a19ac2538681158e2e145448b05049a352c1b1850b06e21cbc2d0911e894f04d4340908b094e29945418a710a1645e2253d08b07be2d6c28584a7221645e48d68af8a2f3166c8d8510ba35a2aea5adcac115fe442c1cd8b5786c6457a335c3930cd60e4c86d908b026a166c3408abd16d229fc1268b670a1a462457d41358d0246b48458b57026a2e145b08b05082e321c3c7880116b619c42f28a3e96b70e9c4b7413587be46b484581350a16129c57c8b5b22f21fe433883a712c52d6e8d685e5146504d68d68b5b082e442c5ba8134a217179451c4b57a35a2da45b78b5715f646cc88587f90ce2179451a510b893a0f7c3d087d520ce0ad41eb8b67033a442a86dd08b21b60e4c8d7868115922dc45c38b9915160934285859b23122c1a8d7c67f0725436e1c9908b0d0246bc86d51d38d0219fc54551af8cfe1a048e783df170e2c1c28591d123a646bc33851d3874e25c28e8c5e514812dd6285850916e9473e33f91b78d022dc28d5c41723a546866028683173538863148e20a33f189433c5173954e09345784f559eaa321a794cf29111944de5658f798d062bc26e3d17305d133a63b4877c8f2b166c126836323410e4e1ef8ce9233e471c1c98f7915362f7c5b991cf16250e4e674919f07be0e4c89b91d08727471c7ff91c902ce2f4c54d8bdf16e62f045898bdd093a46ac1c9819d1dae1e8c3de8f1d149d0e4e5ee8b1317be422c1ef83d30fb60f5c1f4867b00720ad425c906713121f5c0ae87370f2a14dc6e385c10725467e8458bf517ae2f945e28bf30a1244442e78a5499d3422c25e91ad236e471c674919f1736166c8ea519f86de1a0c8cf51d5951a2c245ce8b97049a0d8c386cf490e1933a684584bd236e471c8d691cb23aa1a0c6748b9aa3ab46b489b8af0a3930f7c1f981af07a544de89b83df2292075c1be513787be3c4c1bd4ce98b360f7c5658b9d172e1724314813519d210340ce91c9226d46de5c48683236d3de68ea8aa517362f2c58f84171ef227e28eac59b094e2d9454a91cd161d474e20a8ba0a3a32b5c2538fe6a39f166c8e6519f980a2a9c8dc8b210b36467a8e6d19f13f1472e5b9868317c13ca679488d0a393126c8e151c78a1614345e951c583ae45228e1c57b09b207648a449b393663b5a7f6cfed06e1470632a8f40a37f186c21384d68847108c29651bd80c610e401c82649c5f1e1437b494997120ea452a48859c5e25244428acaa3773e4c28051b995e227e45904ce99e260f5c1c082b5026233a283bd0770f7146de5fb91ad178940068009174a36b0444329831b1e8146ce1d083a712c946c61b1839b0d1e44ac2d087f706e2) (ReplayFast.packedGroup 6 0x4852934c5991e933d242d252678eb21d3a932c59917b11fb608587eca4c708dc911526193d604ec4dc525f8d062e42907c04d241d497615d83c6a4b70b2c1668264a4b348b4195865c9f1b394c6da838b1d110abe7c682aea07b0f9481e525784920e5c1b19134a4ab0164064525384de0da41c64e218ba63882928ca8717260aec5954c3b9f3a135431090fe95d710f42ab8438956b019c61d4a6994d22ad415d8aea987701a40368c3aa49f0f7c1e851e78ae219e2721c56f0af606f26e7c05123cd1a5e285859b082e169424e8696904314344104cd59c8633540e58dcea49b187c2dc51ff825615a2743c57f0a59390e0e68cd499a307340e38cd09c3f3a1c2df8e449c1b2fa44cb854117b934fe07f80809a770cd416b429b84de47fa147c29b1a760a3c73a82871ca534ee69d829f051a38fa69dce1b0526383a14dc29b05520a8c14b8e0c85370a3c144829b1c85236e15388da851f387c70a828f1c4d14be2be852e9a6b104c2d24d338cd214da694cd29196533866708ca69a5f32e469981c91a7d34a669d81c91a5d338669481c91a69335667081c719a9492652b924914b6298c2e48a5ea497296c50f824d141d2966121824715d1295e925924d14b2174452b524d8b96177452e524b8bb217942f58bf8a49349245ff85d517f549262e785e1180533f61488cfca48f0aac0425245808601fa61ed245187a05e40bb8c78987b491461b8191187949160c7818d02ea36c2921c12702c1490609381a89e6b156c2c443b18a8617bc1d886711e6a279a6c1c1ff1b0548fe01f807ea47b187430d8a9101562e828c0c0ab128d0f161b483c48307060c10d8d212302311a91dc97f1786057458747578eae1aba91cc10f044148de0b5816901c60084045523589ee102c22c47d18b7a459c38187d10be148ce831844d0027004c00c826aa463184c304522f825205a2916c339050548ae10c816aa45304f488d470b86c60e6c4d4426980c61c2c134522789c6140a78dcf1b14d52a4e1ed8380950715dc4234a07940e2a4c2ec8a9492872a543408a7c8f5b250c541463d8b0e06a436d87ac87870ad41e141b1836218f430352258962159a125c24b1f0945d62cd87bf0fb245d42d3522380c63b02885c0771d3e442a910c5c10b7a3a620ddc20f0375487e0ec820f037600a4830521d8c36188c1ac4fcd82223f3235ac0670d693cbe302921d0cb20cd430284f91d6e0b5c169803905da3cbc25a521d9d6600aa90dc041024a071c08391e38352478c03f5219897e37c290bc20b0a663a028b4c4f122d1485627584050895484e30382d2a423080c0b04ffb84163fea907c40108be483628d8418a41718ec304520982120202790c24919cd073e79081ce8b8b09cc2e252078c0a12d210fc107043e3e0403f52059c92480e29a8e50a403042c0878198a187430c04051ff86d20fac1c65175a2ea08ec15a8308a3fb18842db50718c2e41c28dfc4b70c36415a1a8c31b06a13ffe05f8ffea31715f48df50bf87c642fa75bc6051d6d425630f909491bf0f7446f40498206012221fc621087d412e1ed837c8a5315c4294501d80d6462a162c20505893d8e0348f62920b041c80e47ed88ea011403f400582ea24142348f010fda005c002904aa3f715bc2c951f980c23c5c0a8479f843a1e7a8fbc053011547d62ab8590a3e704f47c451f187c219e28f7c061086d47b679b8f211f1147ae5828b1ea0ff190483f479f8a1604e428f879f1e6d2c163408b04a3d3349c6ac8c7902de36c28d9d1b306b5137604e80a309b9479e08980c4a3cb10942d840658d0201928f1c6db0d3515262a6854912ed47862858520a3bf01840aa51dd9292476e51191c3874e24da4a4c3bb074a255a0fbc94915c907ce56083b11471050e1f181f703e6050c8e142e385760b8a8ecc5d9169d45f67138d1105be399a623cd21188e45f46125199896e269c8cc51d78e62200c33851d5885e137a8e2c4250a59470e04f803a9d83028c76051b981be03ac1ab51b586520b4a069c0d3096946ce194832f0c1146c619482cea35f015c0464f5181ea3d428d1c6190b6521b6025886ca33f08dc16a4d279a4e061c0b88c3ca0bf00d482f518980c616c2760c40900753a0609181609cfb13b47604aef95de29ba0f8c3e3231106b60d681f1042204ba620c535188131b66368e7d08c63a02718d1c71c622f5a8ccc1b1096d4626772814306f9319e020807e91b7319c62988db1c1d0abe12182aea2f3090c7c24aef956e0aec577517388ce120463a51478c1a18fc1675121828600ea633d12118cd44a619c827e986301ac6185121853a0a1c62d4b5982960e0a4b2c96516b1447e63d910b9cea0a447294c679c7e236c6334c5998b2436e86d839d073e24fa86dc95b076a28aa62ccb0914860e8c4b9493587720e841db8934854f0a9c15682a9052e3162822c6170cf13a7e74f8e3f0532319a7ffc58120893d965238a49176e17645de4ecb94c60ea45ce4e9f85260aac62d4def962222126a2d08b13c630ce30b82cb0c12183427c8f0909652f4e30b83e51c2d2eb6286856297531c243774b119a8a2c425accb5916e525964b2853f12ca15344b34b7b86520d6a585c547130d25965b3854712c92b465858ad10a9615045d54b5b97c2266c2a08bec96b32dfc2a08972952f15242a78980928b)))) (q (q (q (ReplayFast.packedGroup 6 0x23a413b83cf06660b6438182d30e9217d4319426b862e01ac13586b910463d0411682330f66329416c8ca90c660f248588f1f0bea1f6a44dc09b09c61ac2392c48d01151c0664f90d10e0117ce65e83518e4a17cc3e683508be717cc3e6c2a9195917ce329811108ce13942f9877f0a0d17ce32985bb08ce1f3434085f28e4b119c329811109ca40843924889997a0a347868ca49107193465b4881a1263e1a43fc05f02a120f641e887f07660eac5b2487f95760ee456b487b99aa34b2438c2ab053a38e2435c86b1892380c0bd8d8e90d745fc0be81931b0d0b061608f8b22b1219e1f3867890c7160426b483f99c606340bd8d8a907b25fc4a783ad12c520e686e8d64906f20dc6b884c3196d20de26284bf196920ce27284650a0d20c6031843c905701640ab4829897e207c2fb88278efa1da4250482580c2055a40fc4bf244d20763408a3c9037042c23f850710333ea403f4815969a19be3408bb48bfb3e4c281457589ea201a0dbc1b71d6515b600b844a89bb13747138e53051631ea26ec4dd05320a3462944dd9c1e0a9462d42a1854238541568c4c85430a841518c5e87ab0f5426e8c130526303a26ec299055633d21eacd0519fa3072153c2a71d3e447a1dfc16f11d50e5650a8d431475060e6908c470306308c0b88c3483db11a422e8c88834b046c047414382960f8c2bf8f6c81db02ac09e81d48127142429f851e804f009c45040338a1604e428f4027834a007c337809d0062009c01980930af6050a049c0ed10f6024a0d2c0ed012621ec049866f034a15d434088371102313c44e81ed250217f446482bb10cd069604981a511a907b64558092834b34dc076866f005e007c94081ed029e06920f6d2811a6e19bc2fe81ed072a44040494395989e19bc051809f072a281c438881510c612740d18dd5043a219a1cacc4f0cde028c04e8395077e02ac1ea881911461274672821d11390f56337809d013e068c15d8ccf1056087446443bf913e0aec4764395989e028404f8395113e207c0d18dcd043a22d21cac0a3013a028404f80ab1a02334c24e81a3114507b6627809d0142209441e88e710d602ac1ea8cdf043a22e20d2c883106621fc444849d03d903b6450836f0cde024c051802f003e23142b681a5038a053c0f680ed072a186c26e918b104e178c40e40ed9142231400f802f06de06940e2814f0cde07b440d80ed01be0274019809f026e34bc69b855708a6022c1df8829106211bc60548319136127446b48299142024c34090151191206e337853b0aee165a1cac093104a207c24e882b250220a20f6c0a3013a027c69e8c0d1baa073466d41a5918a19bc049809d013e20fc0d281ed123220e42f78830834b231441f88a10c321374940856d06de19bc04980e901be028c017801f0142027c0a783951c5a24343408867103622e444e88c9093a0aec46c8dfd1bc2022c0b388b7034a31946d0815d1f2d20fe462866f012620fc2bf88bf0bc61a048fa88b0907f024c41f85e5106120a641385cb1051231604988c50bb20dbc337809d013e007c017815503da205c07680eb006600c4418827f19c216fc22c83be981b028c04e809f1a7a34c2462c0930d02231246cc42b1089226e2b6855711b113762be842f09b919be049866f113524662bb8557213119be049866f11a921ee340887a921b1a0445a48bf8d0222fa47fc557183d19be30c92811a6e446404980e901be028c050822b0af638b433c83e50d0219bc45c889d116a2324433849d0576399246ac681115722fc2e588c49143024c44dc6810cfe23322bac56d004e0274019802f003e00c40a881550aea050a448c61b0cb522163118ee28127024c076803308b1217e33186730b1d0c366ff81751b4d06862378c2c8127217c0d08919061a0a6403380ed01d603a401380df0146027404980a1013e23548a8889b110a22ac81383f507d638f46ee8cf91cb2366472b82bf057a03fc01f8203024e13ac8984885861a217c15688850142027c7824885804e03a407680df01d6454442f8357221521de8bc83d99fc20b8a0d0d281121a173c488419f833e06847a943d591420aec47f439587ca40c21c6c1cb19b90c3618691b9251618842fe809d0142226c488885f1122221446a826f072a0d8c1ea83dd07d20c3c1c6823b1e350e5607580e907ea00c413f889b11aa22444558911072a0fac70f430d99ae0c321dfccd91a510c3694583bf18fa0c3462783d8861b0274050862106190f6600f803104c221dc04e80a118220f6460682db18250f6616e82df18a10efe66b88d5113603ac0508031013e244413f83bf07b222aa1dfc3bf07d616fc62e43bf8142027c63183bf18890c361ee830c98fb03ac07483f498c332942d18cb087ab028404f83d4989f028404f83db07ad30466088c4f05c231821dfc3bf18f94a2e488890d0b9e217a944c6770cea10a426f85b91eea2182803c6750c76401c90552878c3e16c2942c50d093a28643eb85f8a50700dc16590711da23c1427c81b909654a0605080a31da1237e16583dd11be0c3c08b80c2a4ff3bfc825805f24b549f6016858ea4f7105c8a5527985de1bea93bc683159549b69368988a4d749ac56f527582321ada939c67f159149c633f8970a4df1a044a5526d875e293a935c41715ad1f2e3408b768d2b1a543e54fc99f92) (ReplayFast.packedGroup 6 0x48d465b8087194e01ac0fc80f5196a20dc20185010efe1df43bd87530ed21edc90c84a1063a0c5c65285f5195232ac11b82eb05a109ce0028cb301ee038c630426d800a32cc0438ca703f203dc136870108a63bf42038cb51962026c02288ef0d6909b60438ca7064609cc1368caf18a6317c4054701810e329c6698cb9188a32f414c8c5100061c02669c0051966021c65381f9091632f46588299008a1ad43bcc09b246a32d2002c087194e001464f8219195e0c8c65b82111946043c3bc8c0708d2139466a868711df0a6465e47798ef231f23d8c45d20191de665b84e5000a327c10a8ca1012e07e40438ca700d60844651810f043232bc19180dd0f621d747b98cbb0fe632e429888ee800b1de400247f388b6124465e8feb1961001665b87f31946043c2728087194e01ac0fc80e3000a301c6698caf042e328404b8cd519ae1d747b9844f08b6023a66bccd5196e32ec2728087194e07e418b8cab19ae116c801844e99af32dc3f98ca309ca043c00281a5180d335604388d7194d334e65b87f3194613940878087194e0c8c46b80148fe732dc2728087194e0b041078213180e328465d8caf021614d43f94ccf8a6232ea63ec0e3011d317e7a5808498a7084c10c8ca302ea327a628c087194e0a6465d8483010a1a647bf86c511ea32bc10c8217193e328429990c524211c066228087194e01ac0fc8f5d012e328410a82170e0232ba42ac48110a9308e086810911d3328c0278c069017084c10c82171946202c64f4087810e317c6034087810e08446518c2318a2021c1088ca3020e019c65d8219195e314c0fc807d1efe0a1465488e909ce32da628c0f5008643ec652408781ea09fc07180231dee301c0438c511975021e0438c9e98a308d46528043047232a404c8c5303f2328c1098caf063e32f465b8c1d8902042c42ac4e70d69021e6038c53020e05d40438cbf18a208d4652804300fa1a643628c1d03f2085c42a90c502c1021e629808698cb03dc0718c63891e318664c808a98bf038c07a916e98bb1b3c3b1844e98a7038c07a827f004608d477b8c4d180d0ab61568cac98a303d413f4c4d994a0a9465e4c49988a301c0278594988b32e4868818f0422328a61ac5770a5930b60bd8cac9847063465645758a6a113a043c0e301ea09fc14282351952329404c8321183a15d40438c06983b44bc464d22d197d202e4058ca0900f201c462c285013232a245bc4e1196e120408585068aeb084c65185751975215601c8855110713ec22c47d1823a3f523e7c64d0a0d1b36271840309410aa63268cbc809f0aa4366804f19650aa616082a3997a32b415182a9194a09f465546cd858222d414042c1994e32f408c82c1197e1b346558f0d011e3bdc652845b00ae0a3463088830fa11b3645b8cb3197a193c1498119011e3f4c22d848d194a31843e842c1994e32f408c82c119560a4c45b8cb30d9a32a40478fd3091a32946308307196e0b6c3e786550b72186450648b7997a0a4c027c04f118a32e2027ccbd0232023c7e98cb7091e32940278cb2858332f408c82c1011e32dc24788c919650b066538cb900de32f40138cbb065e3f3c64f85331e4a0b6465b88c9196613ec366886911da32a4657820f04660e2c1608ca0809f013c46288b690e7116c23d8453080e32c2366c4fb023201bc0509145066a32bc07d8fd50646083c64f8cbb0716431443986cd1e8e30741178275051a32f2439c8731972123c044802522c930767e98ca4802b0824034838b02c61d747be86fd002a09ea0b1c00f0022058a365c27b0d964562609c655196d30464738cb6981f05d445c4c0d862a0b6c7d88f98981714d445c4a078416081c1008c9f1942411c651419189ce22fa08fccbd0caa0cf410d811f091e32e465681910552281a505c4e71dd1281e49e86630ce6165a4a7c5bd197924360d28caa91db01bc08d80fa91d73f5c3fe48e981320c7c3ae48e789ce32ea44fc45d1962015c44f48d78b7e32f245cc167193d22d63ad80868f9f32a46528cab060e0b6c3e7475b804600e43ad81190b291f3e14f8a0a8eb7123c22980e701151d462788cba8be3082c65d456584263702230c0210111013e20088b909ca009c23088c90b4632ac0888655116a16fc6538339009e112c2b284f9196a207c84392188acb04647ea8779193d013e2d1804f08021d6c3a892191be232d425e87630d461d843e788b911aa301c23088c909f232ac32a85650be1235608580808acb16ec65f85bf194e0ce403987630d463dcc01384e500da04448278565180e046407d81f904261d7418c8cae916b22d422648c9918a32e477a8cb11e1a3294027846119760cbc200811911721394036835f1b82083c10882131942327c04b81270a6a112c3ad87510d1248641188cb51e5e32a2230c8c519723bd46588401197e0d443268cab1e1a329423082a31959231608c84410a762314249808e918b015c77c48bf8222195428348b988d2119422e8c07116f32e477a8cb08acb025c650809b196a026465483510b7e32fc65384f90c0a3abc67984b71bea15943d344618b7632c46308461217622d683a85f09163123404848ab81323b32451cca921663282450c2931979227e22d808c913b0434100826a8e93009c65e46338c361972135c64f0b7a0a4c18b826b0132025c0088ca91942)) (q (ReplayFast.packedGroup 6 0x35465e8cb70c9a09ec0278595091e021c85c8ca684f7013c52e802d0b25035665e80d504f61f34655427b81aa32f4013800502363ee44448ca681ab32f4013800504f6329c06a8cab02363ee206ac27b194e22d465d8cbd0c9e009c06a804f19461144657833704fd114627a87f50c6e1d9c38e427b997a009c06a804f194632ec1008451195e128c6558c230c9e09ec3fa44a39976013c651820109ea32f401380d500de001408d8fbf19521294455445189ea32f4013804f1946001444e8cab065a23b213dc06b197a009c03780130e421c7437e84ef04ee459c65a822d194a102c02a803a84f30c5c27284670b7e22fc3bf8f730dfa402211cc4f9065e23b20d9c055011906ae272845d1fd106966598ca7062e09cc2708cbb0946281c46b923282f332fc27c8cb51976128c202809b00da09cc2708013000a08e46548315140e1d747b98c0b0895058e6558655184613ec27b8cbf196a09fc11a8239194a32a414f871e81b70a446118013000a3dfc042816721a1006610090f68027209c65987511976004c5058ca6802700644138cb3002632fc2e086dd193e082c29a80db024212940b18f7c80331b7445b8c9e8027004c65586dd193e082c4138cb30a6a006465080db0242001419784a5034a3df40bc838b194632bc08e83f5036608aa0d2c019194200dc01a8099013632a40d58cb482f3004c65584a50dba327c1058827196614d406d81211ece3df40ba838b180e069465740138dba327c1058827196614d403480db024200846118279180e013c6518013197e09ec7b386bb02f21d8c65c87f3011909ee01a8099013632a465a827b07df181469d401398461b7464f820b104e32cc29a80db0b822284009427b803232844138cb30dba327c09083bd079e32bc1c58ffb0e8e0fba13ccc230dba327c1058827196614d406d82910373235c00941ab89f2181416b81b90975004e831801308a100660d58019197e1b7464f8097104e32cc06d8029005e001419784a504f203ec476811d180e328c65b817509ca310465d4279803232fc36e8c9f0406025c4138cb300d2036c27084f90d7632d465d8cb70ec6101429a84a3089506ae6558c230dba327c10180db012e01a447586bb0f6a32ec4138cb30dba327c29a82030b1500664138cb3035600644138cb31416329c36e8c9f06520cb46548caf04660e2c3588cba803312944138cb3003206ae44b8caa80331b7464f8a0b194e00641c58caf104e32cc279820301b6025c03486bb0ec61ae43d986b30db617040908037000a0fd41de86370c7206ac32585f50ab63a2c603835f01ce32dc25d8fad196900664138cb309e61b7464f820301b6025c03486bb0ec61ae47a38a0b194e17040908f6304f209ec4508019045e32ac2268ca508b601ec7778c06941700d414048eb904e1d4465948e9891e1652413c03708b2209c36e8c9f006a03e413f8ca7116f0e2465648278dba327c03480db024200dc41384e109ee13ec65d8cb5196e32fc105809b04e61aec7be87850a6632e422a845b091632c465e864d103d0fde14883f7000e09d244fc2ab1979225e2f98cb6904f00dc22c4823994e1d2465e480b914232ac44488ef180d1d260028293053232ac4768c068e0712ec6fc84b48dbb00140b544a584e632da06dc0db062600d413f44a388d2227c60340db862600a40178035000a329c1928317063a32fc6558ca90e06036c1688fbd0c91036e65d8ca7063a32a41928cbf0c0a32d42fa8323195e1d241e78ca1077a0c5c6558005005e0c4c38188ed180e00a44348ca3196e036c09080370aba225c36e86e11efe1db425284a30012101486e8cb320b6459465c845b02bd1d26653800506260c8c1fa8cae8e07329c1928cbf09f232d465d831d19520c8c65780db01ae0c4c09080350c8a0b5c1de83cf1942157444b86e10f6a1622160c4e9196a20dc16085f70806209a365c20114151ade2de8325053209dc3818785116d1ac619285350b821b2a1fbc29124110aa665982a90b7632f2154ccb30802139422d844d1ee61dfc15487fc858309cc65a883704db138c28041f989f60014197874911d9069619d806f000a046c3a4835f0c8203ea0afc10701bb063c03f40d5800a0c4c18d88ed1955021e1468293194a3bbc6554005810e301c002845b18f9021e0028cb7002b120465e4005996e239c65b827303f209b41608ca302be301c06a8caf0432085c64f90c5197600540028cb90a66058436787850f3a1ff433f8552800b057c603800518ca32ca00ac015196e09cc0028cb3010e329c0fc80e302f232e424786b7034a32944118caa81ab32dc139826d02be301c00a82c1194600146598087194e01ac0fc80f701c60c8c06e86f51976282c32580d50446318c62440d581c603d41fb835f1955005665b8273000a32cc0438ca701ee026c04b80d5196a32842058215042e327c6578cbb002a14cc229848f1971057e1608ca3196e09cc0438ca70d62025c001800f1942085410b8c9f195e05d4762815e8d630b046518cb704e609b40438ca703f232f414c86b119760c8c6578c53010a1a7c35186f50f0a23aa3bcc6830ff91c063c28500858332dc139826d010e329c0fc82c1041e084c6038ca1195e025c19188ef0d6109ce085810f11d109b60028cb304da301c139848d197a32c43bc80051966) (ReplayFast.packedGroup 6 0x5d465190cf031e1a640758cb1000e3d1c0438099013632a49318cb4810f00f436e8c9f01fa455c65d4007901600f436e8c9f009e301c0bc81751946433c0c7869901d632c403180070ef60474655801121a203f413a815b02ba021c65e8cb304d6195406a848b22ca32fa003c04f180e03ac658803d01c2037c009822d000e00ec13c84071965063e008804f180e1b7464f817902ea328c405803d01fa019c0098f5902c61edc0ad820304ea3d0c650822d195243b485883c903ba0bd433c417980221b7464f81630be2036c655880b0dba327c01e80fd01ce013c60380670f6e1d747ae8c310d321bf4003808504ee116c22284571965036e405801101b6058e04c80971145036e36e8c9f007a047465181fd196e03f4073804f180e019c3db8f5d0d32011404280db196211a465c905b1965004636e8c9f007a03f40278c07195e08240088cab023a328c0ba817902c6329a0bcc6dd193e013c603803d002232ac08e8ca304fa3294403804f180e09f46264011809e301c44f803d01fa013c60380670dba327c657820900221d7437e87b70d32039c0c78cb102f2329c1c58e0107ee32dc03c82791fee32ca0bcc04f180e05e40dcc043194a08d401e80e504fd05e636e8c9f195e08240278c0700ce00f407e80110f6e1a640728013000a3d746078ca3219e43ec0bc8ca4831f013c60380450371004665786dd193e00f407280e10026026404d8003002232a465a818f194a08dc9118cb104e606e434c8f5904f643ec653427b871609d2139c03d01ca013c603829104fe329a0dcc03d01fa013c6038013000a03ac03e90cf04e5063e36e8c9f195e013c603829d118a329c1c5884882f3013c603829d007a03f400a808082c723bc70040db88fe063c0424087807a03f40dc403d807a01ae36e85f1193d00f665b8c11010e32cc03a806b007a329c18b804f180e0a446118013000a058c65480db1962011423a80eb0d6a1a6404d80111eb232d413a84f721920a4a06dc163195202846088087196601d4035803d194e0c5c0278c071846019c002840701b61d7404d8cb509ee03ec19a8cbf007a329c4a788c281b7036c04384551965058e65b8c11010e32cc035803d194e0c5c0278c070522308c033809921fa1d743d98f7f01d632c420380db1dfa459465a8cbf0bee194c31a40db809e301c035803d194e0a4465b8f7f01d632c40438cb308b6122c06d40eb808a11d446a4087810e0364075415b802600140ad88b8810f013c603806b184600f465383170522235c0438cbc81d701ac01e8ca7009e301c65e85bf11861a2c65d403d807a058c19c8cbf00d632dc329833d009e301c65e866105561204524403d82c60ce465f806b196e194c27483311952026419b8caf062603ac0398c23009e301c22d8179194a08d413d85f3196632f465d804f180e019c009820d10aa1edc01e877b053d09ee0278c07113e01aa0bcc09900ce010c14e82db0462020434c86a10e121c8c85e8f9904f60d341f6862b0f6d058e65b807300d60cf40028cbd004e03ec0b18cb306a205e413f427b862a09ea035ccab00d632f2149ccaf071622e2145c32906bd09e623488d484e7303c6514251851608bc02188d504a21be4350406b823e01ac01380050b7a16fc65f8cb3034b0cbc185406b809e301c0358073194e0a6442b406b809e301c156806b023f0cac653406b80d632fc0278c07000a0c9408f8fbf1952129475a8f590d32069465984f3010d06960278c0710e6013c60380850102011436e8cb120b6434208fc325009e301c27084a5010e32cc27b8cb7197632d4326848111361adc103820d046632846578ca9079e43941178ca4810f11bc343406b804e013c6038005065e32dc07d827309c213ec27c8cb3196a32ec7d6809b0ec23dcc7a3806b20a6010c652827d194e23d475a8caf1952191487283c9079e3a0a035c04f180e0a641528ca704fa3292027c06b196632f4013811f194e013c07280e702361d246558279196d013e0358cb3197a047c65385bf010e32fc013804f1946001415481a5195608e465b8cb509ca119c2028cbb089a3bac3fe41a5994e01ac65e802700de001414982c101f6069465b42c1997a0a4c0358cb30b7e021c65f804f19460cd419d8ca9195e3ad478387f4855301ac6598cbd023e329c2df82a9182632aa154c06b1966021c65f8cbd004e001411c8cb7196a09cc2728467080a11347b9877f0a0243740fcc0571ded047e04388c880d7021c65f81f9195601ac65b804f194613ec08f8456853f00ec06ac407081632c465a8473103d01ae0438cbf09f632f4013806f000a03ec0278ca3010e32fc19d8caf03fe0cd4654809903f232ac65e8339194e0a4c0358313184632dc32a87f50e3a239c3db4087997a009c0378013010e16f42dd8ca719660a146548cb704e613a4326829f194a015411a90fb007603941ff8407081603546588cb508b620a214fccbd010e16ec65985bd194e0a7c072875b04fd0a7e65e80870b7632cc65b864d09d209cc2de8ca7050a32a41908027000a035422d848d1962141c160878309ee1c8c7dc8cab053e09ee16d834e81ab022c85c8c98810f32dc0438cb3197a119c326827309e6035413d8cb1092232e4419877f1ee6333c227427b810e32cc06a804f19460aa465d40d5997a0d4448640878c4e))) (q (q (ReplayFast.packedGroup 6 0x1114749428787ca0a1c80389fc850f0f9419189e107c20f744e188f513e619dc48689dd1372275c4d183a9081a0d944f7849d123e1c9c3b788e306e213244fb823b014a1094183845513f60a142228e5d050e39fa48fc50d1c3a27ea47ac9d71372247c39388eb91ea23aa48fc9dd1372275c4d183a913de238c4fb842508aa27ec222892f235e3caa486c77722c1241e07380f70455241627c916091eb0fac4e048ef8b9a166469a48eb8e763e1c0ce8e0a91cf3f942cb432387ca275c1f088e707ca23ac19189f68b531a0c4ff432387c20f944dc83dd13860d944d18249064627fc67389fa86470f841f289b9134609241ee89c306ca19d419189fd1bd60f841f289b913ae0f744e188e30e5a1efc124867505fe3bc44fd840d0b32173c2d443238cee19d47f6840d0646198a475c6770cea10bc84a8f5f09bd239e4dc83a91345238e1d48c2087f3068c7c487270e5e1cec3758f8707f23cda0e7c1cf1f11235e0d1889e91ab2b044d681a31561232644f9103053509d633b867504e923166ec8f33113d230e8eb8f889173271409b8960916f2754564813712e1209678b8824916b19dc2c748ab96763e243978693033601ec52a48a38d0227ca450c8a124c204e409b8ade91432624497813d12a906260c4899a913f0fac1e2427786ca09da44ec91f113a26e41dc89ac913b247c1d983ab13ad16de33a85b686470bfc26f431f86460c7c71d483399de0c1a3adc1fb0eb511460fd84508aeb13c42ba4467821e20ca0f6c46703d90a6e1ce829a82130424923489b8ade163a44bc4e91f9906c630881b09113167c50b40b98b3e02e2403c291100d21ce27590f890df12fc36647b189ca1ec20c7c623031d08e60518238884715f4211486b8c3640d242bc0ff247d215601f8d3e82e705cc90b48538a6245a2424c611241520a62b8856685ab078416a430b83ae0c2a413c6130b61070e10a81c2904715ec84042c580da0b1240fc4f11881203e3089146901715bc7c74807867a30a23fdc021120d152629f85488cc3198456847f5926a436a3f9c5f500551f362f1900a8f67101c296478390a63a023b6cefd09b51d9e08a90588ec30454645475b820240123abc20324851d462bc85968e930f7c1f291b08e8f086437f4723866a18148354721841a406238fd1951d291c762bc861f0852135a384c33705051ac62cc85cb0a7e1ac237ec61d20791be61cf86f187d61b82371c62322b909f613e85b28d631ac478c42b38bb209bc15946e186d23cb236fc62320791b7677e8fdc8d73188c84243938a8e0e4a35bc5790b251ac6883878c8d43176c1378e608d2b105c284813922791a2e7348d1305ba39da186c30d18e11a1e214918e8cc319842a18a968cc319842a3854d174519864ba853f12ed196604c8f828c9f09bc0ae83908c73057415646378baa453231ac36506e918ae2bd85968bef37ec6cb817518b517ce0d1821d07d63cdc37183c48be312744d985f88bbf068c1e245a58c2a45722c5c6130b6d13ce1b487ea89df13942814297809610643ab80ae85130a5c14444dd92c21a0c4bd44ab83fa0882252c6590cf1128e0c28ff888a3060490d444d826e04ec4e4442786ca238a1fbc42924990fb62e591868793320c2608c80871733146dd4351804600d40a8434f898a130c75840d9822a031a068c5510f2e1e643ac86f3089603640688220869b061491c86f11ff10cc627690cc83eb017c02d81f4864b494c34a9142862f04ac0de430b8256083c0de42d5822a0b0602c80c2855b04dc1cc819522b6446a155c7fb0ce10a86306830f09f2458a14bc4dd052e0a82003c0070bbe0aac2f185d717f10aae2ef82ab17fd0a2626e82a1052a0a2462b42ab8b3e177c56342a980720b3c16a83351bbd0a8e01a802104c90a7e6e385a68527185c16583dd061d09fe30d8ed884f7105c2d24277849244d213ac4df09b6102425d42738d022e0a135c61d0cc508be1178139027626da117c9e9026e2b720eec0a300e60ce4879418993fe04dc5784087a3d2021c0ee8d23031230da0eec17d02e630920dccc3d10d5063e2b991f08317109c297417f8d8205020bcc613059a10b42d841638a7e40ea0adc40d101d047e30b82cb0c19036e0a6870515250356255901e810f349c0bf8193031501ae273820d0f6d013e19d90e8807b054c623401580a640b2009c4e7020a13042ae81a90dc21b7c3b686ab093e00240574011821e40a2003cbb310de39ac5de4005800e047c36e8c9f009e301c0088ca302ea001406b8013062e0c8c18e8cab195e32a400a8ca1079e43b487281c5120a329200ac6dd193e32b401e8cb700d6013c6038011194605d407e8f5b1e021a7c00a808480d700f407380e501be0a8c4114011807a0474003ccab000a0c546548317050a329a002cc11002200146538007009e301c79d8c4c800f1b7464f804f180e30b40358011000a329c0b1803d01fa013c603806703723d72002c04f180e00140038ca5045e00f407e80e50022202c04386991eb209d406a870901b632ac6068ca904ee1b7464f8163216640741018ca081ab001c652822f1016021c34c8f5904ea004401e80fd009e301c033815b02c61eda043c007194a013c603804310161b7464f803d01fa01f4040817519460054867400790161b7464f803d01c2013c603801302f2) (ReplayFast.packedGroup 6 0x4632032d1ad18ba2ae48458b4b0a162d145aa89610a9a2efc5a7878d0b32172c0324c618af60f7c64790a7017119be3378bbd0d62318473c8c6302a61a044be89dd15a6228410e8c650c3615e413f83dd152209344decfa11379319673c843511e23542631cc610cde2ef4358908b235a1a044be8ad317722ebc478813b0b32142c290878717b22c32630c66f177a1ac41ed827f086a3174340897d11e2277410e897d02722eac2ac86611c0e359c7f28dbf18bf05745864c5d8af6323c623866101710eae41d83ab1ac1315e09e81391299314e31191f08d731ae42d2888898a31564443468f8f0e0da43474c4d818e045c32f46b18d62312e2b78e08989329ec3408a90988f0f8c8534c3f9fb621248598e0a8e1b166438645a195aa168260bc59906d21d163a2889e9193068c4644b47814a07544a7c21b0d6d218e1d9839b12b11ac648d8915177a1ac460b8c45168e205461f8863129d30fe1f3827e90c715e47d0861b187e1a0455c8b5110c629ea61fcad315222eec431c24d05763d542068ef110c6029424d8851212e419a5a3cc45102a253c285861b1dc223dc0d18c3f16a229ec5a38af6987f1a045488bbb17721c6c5254c178d6215e45de89151126221461f8c17129d311630d8c418c76196a61fc5791f41305e60588f7027a3cc43c886ed1f863cda47bc8f713b9302e569868115712ed629d8596922b245459943c5834600cc84783c4968f0da42cd82bb061f1d141e340bf8c4602fc187471b9e3a091c1a1871b0f851ac63588b450d022e82522c5d914891ac6358894f975e1a045a543c18b3612742858417181640ec895878d07823ed2358c6b112372e943408b468d63205420b891b16aa2d3c3588b489237246c34085829237105c3408bb9231a1f043c78661190d24563408b22921302ac0e948fb8b321d1247bc681138923c65d291ab1769234600e92250075230629a91a6914f15cc7f148998c363bc2446c20f03ae08aa416c3cf037d1b4629a894e828f00740a391208517047414545718ae225f41cf8b0c8ae30e841dc895887930f2460b439d8b3a38820c6cc3f031a36420bbc17b02ee312a186c5770ab109ee30d8ff48373142427941558c2e1822078c54d02720dc2077c0ab05d103862e79184819f173c8c640758a823c62039c6130cf101c62b8852c80df139422540658f7e09ea014c0cf00fd00760398681073a01cc00e868110590076039807500e200a400e806f00ca145c0aa8681111a23ec09d8d231aa614d46ad406580e61a0403288f70aae23ec44c807100ea05746d58db10a6236ca037c0730d0206e447b80e122f604c447d91170f1a1efc014801d02a215ec037823b1a72230448d827f214e449c47889151d5a2422037c0e100e603c4077807100de3bfc44c83f5114e0fac18640e191a223ec0dc88d111ee038409886d102ba2262368c541043606548d286d081c303bc070822b187b0f8c1be41b980ca03bc070807100de06e411585570296021a0dcc06500e201bc2ab81b890b7052c743406580e601940398681073b01cc44c839d10b5234634080728b83170471148c18d0601ce03988c08b83170471448938c3a47c21c3c4170d610e161c383851b3d01ce0398892909b15dc2c7407391a201cc47c884c87130e2472d4c3987b609fa2f3c57723e9160e2c18c3917f6179c5dc4c398bb6173c5da45839496296c2e68a5e83db07b464b85831d9107b66b781ed192130c62149286985b04e40494c29850208d42d94c27813e35f2611cd11039a381238dc71b05c53086413925a977b2ef45a9867f16a92ef63408683177902c605885049827025404d8cda982331740b04c0f869639d2606cb910d062ffa3e2c7c50b8d302e24e8cec980f285c5fcc34306962a9a5d9c4e309821404058cf9301612e8e33f8b8e903f025c40f4b698cfe2902585c1bf025d2b762868b68944f2b7458d8a27076e2c0256ecadd14b60e745c84add874a0e8451d4ad196422e741f58b42958f1a04519438b998a0e2c66484c51b892a5e7658af0942f298c50783491485282e5c791d11739281e2048429246212d24e4c4e91f7526de08e835c89a7134c82c4989823e13e483842c981ee12ca104c61705921822102c205040607f41048dd0840b26240fd82051b1126266c18d7e82e326246388171184d26260b7817b1a9d061e6928da7030e30e24bdc3dd05963e9a405c80b0b2525de29f8b0a92a713e4903494f8f62415481f491f812e3d32486c5330ead0066271810f00323d5a47acfa50ce123ae015882887130e246dc48e380ae10f244ec22f125a04f44a948478156333203ec041020e060403e476f81320c543ae44db90e63f0490a43238af2198c26d8117064516a631085b1087e10b21b8c41720e609ea191c4db1ada135a143c3e507ba270c1f089b913de0a1c4f589d713460ea48bb892e850f19dc143852d07ca0f844dc83dd13860d944eb89ef026222747c48727064627f448f88eb13e50c8e1f2832313fe0dc4264c2ed10910dc61f283e1113a0c8c4ff837113ba1f7449789ef0362114c4fd84451346453c79543718cee211a191c3e50d06275a143c3e513ae16a433b884707c20f944dc89d713460ea419189e107ba270c1b289ef0cee277447a89f3121a0a1c176901713fa127448f872711c627dc212845513f6)) (q (ReplayFast.packedGroup 6 0xc5c78942058f9a2d1430c86631ea205ac34389e51e4a47ec1ab811724b20fd40df82050bb21a044ce88f7140a28cc6608a22840b1f345a286190cc63d448548af702d6279479283f523f606fc102865b1dbe2d3c34384b724b2207414482570fca00dc22c8aad0d221a0448a8b7902ba2c0a5a7cb450c32198c7a890a915ee05ac4f28f251bde00f43408914871b3384668838d1b952d2e2ce849d05552d1634086f095ef009c33189e51ea223b2378c6f10b96179451e4aad903a0edc1d28b0294bb142c60d4a478fea476a390c4f50e41291602f803a90ff0dec1be82a310fd28960558cea85570da415549b3815626ca3e6c7cd0bde175c40e4a0b8c3a231e1f090aa834306844638d7718fd11be8b98c7708de3a524fcc935074e288a4edca85171a0aec59449b3827200124c2c61f1db125e63408a4092b3054c00243a19ede2ab41d08ac292a30f94852494d8d022cba2b1c67f0ac524ee78f8933a4623b4448dc6450965245649b85d912d923de4ce8a2d034628e23e6c6810f9922b634085eb915a17ac2ec8b9491d710bc94348e59f2a165a457c56f214922b652085d11479227e2f48a47149217645db45e98bde17a42eb8a5c90430f8c70b48158bb22e7a401c285225218223f2c027085a16c23e6d1d914611e8663c8d590302380a2dcc1b3235e16e23a1c8910c361d0c19147738d022d3a3b8c771179e151c4c247718a9a14fc4c647438c4e254239bc02712351bc65c585d914751ba601c802504c906563e689330f9a0652305d2130c151b9e33a865c8dc33d3c24a46d38da61b5624b8d6b1ded05362a1854f127505160a681448da717b442f46b18bba1a0450545ff8d0225c22b8c68115910ee61dc897107662b221dcc3b91f6d158e34089d4828b051401d44c78cfe1a045c7444782560542207c50b221a3e221cfc61b1dc10db62bc8c5286d7276c4ec413386d20aec09942ad843a0ab2187c61d21550aae15d8e18849f068c28686f0839f0d8c1f64195948a2ec2099c49d0a1a068c3a1856280cb01944be80650d02258206ccc3f11d501960328577073e2ef440a80d91cf204cc3d3819516aa2a446408ad3043a04dc1bb872d0e5e1efc37581d5247a02ac5d086b1081a437c6208bba832b1a045a48a7b1572151c126813706ee1cc440187e50ce104ce06c8e79073e04cc5aa8ad31666087409b8959039d04ce06c8e79102a0e7c3408b4916462ae42a381370fca230a06cc81500ca15dc1cf81c5177a224c15583db187242ac853824f11ca23845aa8a9117562e8491e8bbb043a15c42cd80d91c16163c06d819d216e20a429d80c903a22ee4586849b1dfa1b9c374815d0ee61ef43698775198e17fc78e8199032a131c22382b90082042c09990c281b32eec5d08bab038a2ebc286849d056e067462f80d8856f1b542b140d987b63acc3ed922b007212e466480d91b19093e18785771126071461c8c4907b6429c3408b450156093c70580db216e032409a8cc2849f31245a88b4b168a2d2445688af15ee04d45a7850d093a166c2a385cb0ce21fe440087bb0ee21e843ea87eb0d2634ac8c684c71dae20842ff84d906d60db4127840f240213a410382b71ea50aae40a82ab16aa15c41cf8b3312b22eac5488bbd0e6e30fc3704737873e2ccc4ac87368dc31b84586473797562ebc2868b3316aa2ee460b8b0c85570aac187c3a7186d0aae032881518922ef43408b491646151c1878c3f16a220a42cd82bb169e126c2e582ab0bfd0c3e1cf88150d022d245918b4b03460c3c39b8a248fcb172c5a746f193664452187cb49169614345918bbd0c7618445a7860915ee166415a8369061d0e7e512889f11ee01945de8815122a323c1cf894d128a151c5aa8a9113f21c9c39986f116661f944bc8c8b17712456647839f18c224544a28c0b1892427c12687270e661bc46488b54913f289447b8bbd00ca15dc449839f02960f8c623881504fe3a1c60f90af0a760674630889e873f0e9c1cf8b54913f251448a88150e6f3124370c89f06d22d442cd82bb22120f1c313873f0e6e19f41f486e099230d9434083ed169d30de2b88af6944b30dc57b4959833a068c7058bae927325641d383a5127125664ac83bb1449322e2869264986f1a045864c1b83463b5a60cc67d04260fd2348cda71b5e36ac61b8dad063e1a424a2c9451755136e108816a89873a646888ea71d4636d43688e908793157426d438b87160f240bd84c3174f2e9c26084bf1a0d2e9e74684c51a150f261e48c1b097e131460c44c39a1a3a742618e8e959f03d407b86490cf92536569894d0a8e2b3a4bccbaf12f2151c5d3489f87d6227c88186e09903320456940bf87ca02fa335c3e30cd532061268a90924b315c4924c7d86a20e02613c1bd062e0a8c54949db93ba14fc4ed40c7822e031a31cc21d0c71246e30e8c5d0cc50196032891a803b007461345a9803a16a20bcc01d02f12b6600e8ad898e30074911404f803a013a632c01d20fd318e00e8ec083e300740f8442d803a10b2434c01d10d1317600e8fbc977f00748304227803a089a411c01d10452d1e00e8ee481f7007407d403b803a00ea358cb47113119be3ea87c680cb2ef4358866f169a2d5403289c5177e30e455c813d1692024c3c887311bae2bda5dfc961168a105c2a681390a461e343df8b4f0b96) (ReplayFast.packedGroup 6 0x1f243fc872913962b142ce8486887f06e4340843e889316e463d443f8ce21fdc39987ff0f921fe43c48729087e112448a8abe8893252c06986190aee42145588449139510fe06987332236272c45c843f090a25b4332848784de11142e3443f86c62acc0ae8c8c85f72b9c3d040d3926e2854559899c807b006c03c86190372081446c86631d4627940a98d5d102e0bec7a889a706ae3c940b588ed0d0e034c08b8c23007a3a8468884c1124d0bee75186190cc6116c16c843f05f20bec2d4827f224e438c68880370ade04145d984b91d41006e00d80790497186441041b98fea121a00dc079040a2c4433887f90e521cf4647801b047627d430c8e2d162206e436f824a83732c4436f8a14803701e430c8e2d040a2c4464781b90d02006a125ca011d76284a00dc205162219c43fb87330ff21cf4394801b0496252c55887e508932b141b4864e84970d8c5738a81128208fe3278a86803719c43fb87930e661ffc3e487f90e5224dc425884f142a28b45028a3d146228dc8b5823f049616745ec84450892143c00d41b98c32196c331925920263b7c0dc811722f91b7e8cf82051cce3b3c47c8a68887f0b640dc843f050109461f2857f224d06e62cf845b1d4a426c7138e531e8a31ec1288ea280f3081403c86df144e19c43fc873d037223743728681139e2ca44ed8369078e06740d18e0b17011b9610286710ff21b941ed8eff209630e47898131033a1a044e78a8512122d7246ec1b9040a1b7c03c868111b9249679d82851ed5237630e83e1144e19c43fc8789139e25ac8558b6b00662e04226c56f112506e634082050dbe289c33887f90f1201e4226871f16d623745948b7703722e2a46ec71f16d60f8c77f904b1e2604c40da8f3117011c7e4f4814b2081113622680788dbf1a044c78925040a121c33887f90f761f54695914b081a1c7c36f861b10d6126c26c86270cbe3d4483e86b68e3f121c33887f90f7634ac8a5840d130e019446e889910d63d3c77e871f08ba118c63b49878aae3a9246ec065130e23741238a7c931f1a0403c83e1040a121c33887f90f7634ac11d837a924b1a0403c8205090e19c422687f90f7634ac11d89e9073e1b7e36f824714fe168453e46df946a16845194487874a470a226c61d104101e63408205162219c43fc8729090e01e436f896a80f3081458886710ff21ca424389cb0f121eec6958079122a092488d844d126d24564d6894b185a2af203cc205162219c43fc87bb229610342cd8729090e272c2bb89251296245403c49258e520d8c8b64487840a2c4433887f90f761ca42438924930f28cc46e8a30924b249451d8a8515ce2b0a492cd2b1177350c1ca824714c9121e1028b110ce21fe43ea87890e521eec45d896b0dfa121a45dc61d07ca166c695914b0476103405f90ab1176092488d8a35027624da45dcabf1576058c55e4487890e2dda44ec6810cfe2c1a117c89d045e261a45bcac9116e446a3d0d11b128204dc4d246df95862acc4e746b998ae24944d745399c262efa29bc2711b6914461b1919c890b25b468e894a8727121491b8392890f2dac3858ac2890b0e4c0b5922f04221e82138c16b245e0844649837c803705744c785370a721444286820d0036162203cc2050ce2200434987f70f261ccc3ff87c90eca1fe43dd86810d7210348a58b4d12d62ddc5c588bd11762b0c222848502ba16742e2844917b2263c2e384870a724804288850f04e201e41068f528d73081433885770ff21ca43408ad90b361b7c4e586b9158a2744559896c8d731ffc3e487f70d7229cc55c4ad997162b6456146df840a19c42bb87f90e521a042cd86df0172019456e8ac5213e2a1a56ec7ff0f921fe439e87f70d721f94539c44514e6170a36fc7bb0dbd2b662ce86b89397259c55f8ab3139511262ce862f0892170a2e2c59d0c621712539c6270f261ccc4a59089131d06b60b481ad02d51ae63fc87290fee29cc5ec45838b021ae20cac1950b05272608889c895670e6488e482d842e20b24dbc32d136d2ab604b8c12833f025c0cf42a18542182231ec067218505e6103863c814302840bc401184020042009c2070025237e30b88de8ee31dc47064aab822a30ea0f8c1f1206d1b7e340867f0dfa1b7c0a48bbd171e23745b140bf817e38cc7ff4a67a45e36d22b8c67f0ae128a67488e9908ba3a8a4f6c54f13d925de77e84d6896f19fc25b454d8cfe1532422c977108927b62a1896682b7056c42d49e987c62d624c7c15d1a663cb24c5cadd16cd25de20f814511fd24b64f489ed222e24b248ac5570da60e4a049c9870126263a40ec25718f91f361b4925c8bd725c41c98b7c86c30bec1b042058d0208142f543a7a3a22e3a1c9c3a707251b4e9178c1e8bb300dc25a454d945229041d28b06896f25dc5e8854d131d09ae3408964840b1f34541826b191e08120dcc59d037109ae102826b01c6039c39b426b840a09ac30e90a884d7081430e87cd004e2d142d48687004200dc061845904d63bdc3698de3103a19e42c6868102a62c4448a84b7007a176485b887b13a1207617c91a28ad700ac2b547e59fce2afc5598a671d762aaa348c5cb131508161028a830f9908165a2861913ca42a40138ad9040912de48a8a15146e288c3858a34840b2d1430c89e50cc63d4479291fb169e08148258eff07b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc231847b02ee3a62243ce971b5231e2242ce4908d2393221fc43f127d0ac650182b1126111be75f8eb90902321221dc0610875112614c82951d32118c74842df9c1e33dc16f8e3a831b0b74368417782ee0632223c037004a0542221c4751da510fe33f893c87d30bac84e43c7808200fc00241ed98d211746354107820e088a0d0c1a103d90eee49f854514a10e4e49f8a5114560e4c0ae8dc2872729442228a5e85c70b8c1c9848108e631ca1c9cc7b08ea3a421c7cdd318ee119463a4383a29e06cc1c143718a6a3a6a1abc46f18f63a8c2348e98868b05745284325949a127452a42fb8b3a18a419242e588de28a2171cea318ee11ec74742db9b6e36bc3298da285671724128c59906e109165b5853f16ed07f63dd87d5229643d426c41b99e7a165a0ccc53f0b41065e836867c82b742cc33e4159885e14b20a4cb751315050e2cd8f4880371a040a189650035050e3408143003627b4541896082871a040a1801b0a9e151c29d8b49085605620a1c01b0a9e02fe541806480f319fc5be401b80362c1400d80790d0225ba03cc681003601e45968369147e08140dc86710fee1ccc547839104de2e4a03cc01b037228fc05f8143040a19c43fc872905f63f9c54483db1dfe3c4c85b814900f20d645cc8a8f068e368a0a4c01b037228fc05f8143040a19c43fc872905f63f9c8258eff00be08ec3fb87330f762e3471b85a71ed6199c1f48a8f071d050e34080bf040a06e433887f90e52006c4e98ab31fce0f840a18b6f1bc62e3433f8ad5173209fc5b04143840a19c43fc872913a62acc7f38a0b029102fe3408205037219c43fc8729003628fc05f8a8915ce3f9c0a4824b02b62e32078c1350e3d02fe00d8a3f040a06e433887ff0eca1fe43948197173202fc0788de31fcd03c628889f516de08ec8fe9095081a10ac5b0814316a102fe1f28a3f040a19c43fc87290f762e340788fe7017e2dbc56a8b610c46385a0cbc01b040a06e433887f90e52065c5c68de304a23f9c2888b6e832f006c51f8205037219c43fc872901e23f9c0adc2050ce21fe43dd80bf16de2b541cf8b6081e309244fa40bf82b627a200dc01b017e1a044ab40bf8d02006c44e8205003603c40cb89bb0332288c1dd8a71017e2c0403c861915e60aec581859d0ce21fe438987890faa17ec3138afd185a2bec0fe82bb05c60b9411d80ab212a2be205fc247017d066651183bb14e22aa409b824323ae0dda0cbc681032e03c400d8a23077622741f18205073e15ec8938af90e3e2c042d08afa832f03c400d8b110d0208140cb8a2314e22aa4121889d0c3238b447a8af2832f1a045118aa9032e2c02078c6810036227400d82050332091455483e1137618746f18b010b3642ac57d80f11db22be2122c89d14460eec4dd8137048a2bec33888c30ff22bcc3d387890ade00cc57f424594460eec4dd81370aee1e9c4618af28333006c647889c832f092405fc9b11a55006e05f801b02e902fe33f8681048a006c05f8205037219c440086930ff21e2439e872913aa22dc5458197033e2dc20cbca4103720acc5a9807b16fa05740cb81990262071c82587cd165d0ace2ab86d30bd502fe102801b017e09140dc86710ff21ca43408de3116d091633f8245003617fa122c68104890ac60ae8a08848b02fc00d8205037219c43fc8729048a19fc1028a41119a2a2c5738ac903e200dc0dc8b7d02d244e2122c0bf047f0f9411ec6211c2d087e12b837a828701ec27f8488826b216c0a1842503e102fe00d84c7003605d4340867f026a08140dc86710ff202fc00d878916e227540cfcc2d16f904d600d813502eb1a0493841358cfe08140dc86710ff21eec8a5840d00361a042bb81b916fa0574533852c817f1a0400d8ba3040a06e433887f90f7634ac11d801b026a27a45b482470cfe19c43fc87bb22961034695823b0b361f5406980bf151504d60dc86710ff21eec6958b69049249ca069cb710b422d8a00dc681003501e630c83db2156034a01ec3db01a5006e0ba8079003600f46f18205037219c43ff87c906ae04d44b0896d0b3a09bc2e3844512cd04d60dc82050ce21fe43c488010d2601e400d803d1bc605d410f8357033e08f42ac8135072620745bc828104de393a11eca7b14fe01ec09c85230336104410d86b714f9067e10281b90ce201e400d8175007a378c10f86190ff21cf485583db033e25044ae836905760f1c0ce81a31c1625a20cfc03d037201e430c82050036378c0ba90ab07b60d5c33887f70e6608fc09ac03d07b6081403c801b1bc605d41ab81b90ce21ffc3e4821f10021a4c3fb87330e0e1fe439e81350ee649445958b7900f60da40ae83c7032e071c0cc41358b3a171413791430b8e18bc036813500f6110c22282b305622c941a2823d048a0b6c1b4819f078d04d6591813506d20e4211fca7706d208fc5404357837219c410f86190ff21e2439e8937140a0d5c51a8033189628e21abd0ab07b628b41b482bb078e067470588f6843f18644e2899d124601ec22440d3903a3bfc82580d30fb507f619e865c82eb1a040dc820500f2116c01e8de30c32198c4f28f512372269c1ab85371e4a23b434381171c0a31ec68881fd02ea00fc10f89410156258a069c25f088d00f600d8079040a00f4340843f037219c43fc872901a60bec55c86710ffe) (ReplayFast.packedGroup 6 0xa041158ef70306204c14a881082fb05f41be4271904e0812132cbe317aa30b44f8424fa456203a0bec37f0cee05f401c80370dd207048e2824f00360f1462c82650d0e3142132c67522e216c421685590cc214dc7528d0f0a1d093e0be837f0dd219d41548279114a4584413417d86fe05f413283c504e223ec00d885b049e45c42a7883713f90f1600d91cb078a38d43418b09172e2cc45cd8a4306d209bc2ea8fc484cb05f41bf826504e20cce54182a302d2006c62c8ecf00ca06540d98455072631ec72988fb237a1122138c37f168e42841388f511615099600d8c5906fe3b3c1ac87e524922a0c73a81b3054e285a0bec7f706fe19dc33a843f02fa0994031805b1de20cca0bec37f0cea19dc3fb843f0ee6097c4528827246a05f4214893b0b4d05f62ac8661011a1f8c0be443f9d9e008c11b8257117221243069249246a175c21f84430dc217aa221c5590cc201940468442887f0d642c7853b1e8a067c15389f9087d24564fc819e8fef0dfc33b89150fee0994031852c8fef0dfc3f2cb470fee1f94097491586fe3b3c33a8023006a08dc12b81691172212480f924915060d6491a8065011a0a9c1c9854d06ad06de1f981b68be72d048f5899913fa17cc5fa49098d060f022e3c5c712fd121e7d786f887832d945bf8b3117122e6c4b283c116e507b6636848703d923ee30d88fb0645216e42d8b7291f712ec476c6b701f2190460c48dd97222cf45fd8bdb163623745fe8e3506d238aa43dc8ed1721212e59886831685177e6018bed16862f845ff8b210bbe142443d45df93fe2d0c5688b210bbe2fda41fce350a411a3e48388fa8baf0f142eb868312e62c245cb8b3116e62dd441f884b0b321a3a47dce130c923062478d0390cf920fe4eb897302722dca28fc8b723f5061e0a4885b1c6a147c3c687870f7e1cec46e883f030d183e1eb860f07a1182e30588f08da715bc369856891ef2cfc4fd8bf311ae2c72231c46317991c361b4870c91db2cf41f58b1a907f105c41f48dd96362ff459e8ebb1541234630686070c8e3e6a3ffc81d0d061ffa466c93308123b4245cc609123618322ebcbe7132a175c2a08bda902f205c4b948b783ae382a42dcb1317ae2f745ed8b3710b6471c43dc36911f521c62bd8bb482932a345848b9716ca2cc40a48b8916962e6a42dcb1317be2a6c75d8b3690972dfc88b8b72907f16ac86f85991801183e1e7867b0c1d20e67b4838c8bb3105c79445c5987e47ec2b789071c16159c2ec81ba8a9f205c10e85c50a9e2f5c54d8bc1166e471c24e81a301560ada41bc5c513c227dc4f789c313e615041e045c5827200143ea80ab0b89207654689d716122d945bf8b31171204cc5cd42b385662e7240bca8d13ae2d944d98b72901f2b3c0b548018d062e5a3ffcc05179a2c845f68aa713fe2fdc0998b428ff735a439a47f78cee05ac10885928fcb19dc0df820f0b2505160a291f88f9b27fc5a1899b0f9a2e721e2cad116b60f12128cb5b04a10ace5c88965172e2d941598b728fab2a3453c894714ea26ac2f98a9e8f9b2c842f98bf686670ccc303860905930b2433e4333804a008c3238645059e12cc306415b8cee056c2b442c99e3e0ccc1fa803905911f2634185be8f431a0c54644ad8d062d9213cc4ad0c8a181a02cc8df00b20a4a021c04304f1051621281448f3f085c33e45a78b4e12ca3c9c05902a11dce308863b0cbe46c4424476589661c4e791867c81a712dc2a680d28e0f1a0433f889d16c62e1c5b88b9506d2142c20b92688ba319fc4a640d381a6131a1d3c3a70bba17445c546e58c22310236fc67f0d0225c42a38b7c8da7410c8fd40d38cfe1a041d380d2833f19fc8db868113aa25c41d386710ff21e240cf46d18ade17fc46846958c2a3b6218bc7db0cce0c5a327c3d70c9e0c5a333c0f505a2193a329cbbb174212745d7464f87a2085c1eb441f883e0512254c52509510f165a189ff1642266c5f083c517ed175e4ca8bdb17e22cf44fb879f172116fe2eb899a8b773bf42df80390b7512a6223843a830f12a459a417182e2061a254cb65161e2a5475d8bca85530aa4254462f865e0d72305c60b17b6104420a8bc68c17104c20a8bc08bff15bc82645ef8ff605a22f5c6151de1175e590815d17d9171e4f085c5966a2c3c5e285f316c916fe22991651dfa03e430545bb8c22203c303424f933224bc4c8899312be26544bf824f128d169e322867c8a9f2a944fe8bfd17d62f7c34a8bca895312a480f4251979a2ffc601825117c1118e20b8be0852b0a5443d417788c605dc63d438d8342153c3f1417d9eca05f4752429598120a541c645a1a3ca19cc8e2450f8b4217bc28745a1933e175c4d1454f8a4a47e229bc9dd17422e944be89b3152114461928a6088f71f8c7fe846f88f611bc241847708fa320a287c5db13f5121e23a84691cf5121641b88391ac511ee237847b08f211c464b447b991211fc75e446f88de11ec2398475193511ee64a847b1da50d1649f834514550ac668f8e851c72326c6e482e110e20ac2221cebf0886326a1c7c38f090d0eee77e90e70ca10e2e2428c5a82fb24e4525893902fa25f20c9c99907162f2a0bec93907462c320a6c14d077505ee0bd8e4f02fa365a0bdc19302f6367227fc4ff0b7a16fc74d44ff9c9216ec72a44899d463a442628d1088c7)) (q (ReplayFast.packedGroup 6 0xf6c0a287da82930b2c42441458cce309a067caa304de29d2016c01b172e2e745cd8b09005a02865b28b9b093a2e22019c01f07b63bfc825864f0066028417a82eb0cc5028600f8eff07b6412c327823700be38dc18b8619188100ce00f904b245e0f6c32782791dfe00cc12d82cb05d6492400d8c591cea36d472983450b7e06e46c94033803e3bfc82583db0c9e017c71b8237062e05141ac813104f2313c61080a1083e04ac1e9867b0ca23b9c8b080e70daa3bdc29d82a702b222b4019409385b60d1c91d8e6f1a0613147394033819e0a6c33887f90f1219fc049892d04ca1a040198b70828b08dc02f8c4f028a308209ac1f520f503c6323864501f5034e1f1821e803f007c06983e30a3e0df202dc05b06c1034e069801f026a05a464783e30dd20dea069c0d3003e006c09a80f1073e05a40a48c8f11ba05f41f182790af6316481b84b9106208ec2f78281187a04c40c3853b0f5a1dc443888e50e3607840c94169803e092c09a40f18dfa03c20a4c3c1172104d60a481352492007c069801b18b20f8c70b836d049e48740b48db51cea0ac41a585be83430d5c0324149826a492400f80d3003631641278db5068a16fc0d0866b121104d600f83e3130a007c09a80d30036378c0a4817d07c609e462c824f0d0616fc60191931641034e00f80d30af6311a14dc3b71291034e00f83e31c2e1a5430986170e3e49241ac80d318b205a46038e7485032cd459f8a2f15ea2cec5a0826f093a392a0cfc49d005905f652f8a2b145e29845278a550a22283c2ce850b0555056e1a38a8c819f19fc4bc4031856a126c768402da28219bc31b401f850200b400f819f00360db4226815b1c620b240188de302fa033c58e8af513822c3c58c85cf034641dc93d40cf8b360bec067836905361f7c5cb873f11ed033e20b859b167e2ce459d826f0b9e033c88886970f7214c43e2429b86d2167427987df0e6a1e8c14d8b8914ba275a17dcb3513c22f245b288c917890b2600d8a6114be28ac51789a3148629542ce836903461d1215dc80118050ac600d81588503007c1f0830f033d05f60be8b3c8343068459e419f803e378c924819f005a0f840ac828105530a3c590428198b2093c6da85bf04f206e472942799d9e0dea0dcc26f100106869248bfd17fe2fec58d887b144e0bea0cfc01b005b007c1f0861721a600b40d0801f07c21a540cf81b9050249240ad817d1c62177c13c828f8d062c2213cc369095a105c7a485991001056e0ad8b72837300b4140884a805b0a040dc802d003e0f8434a819f0e0e09e2140c01f0c2e31020dcc1a1033e007c0dc924884f3068400f86171882131a016c01f0c2e0f8433c85d10c7600b20dcc63b07c21a5430b865f06a6212430382eb0eca111c1c041a1803e096c763419f803e185c463417d97e2296c4fb8bfb163623245c8414d8a660e42099c613185100c600d8b1f173609e44fe401f80621b4c00f403182fa007c01883790dd221fc85581330c220cca099c01f00620de40be887f150605f49248359003e00c41bc86e91d9e017c9178065229e1154153839300361a5421c854d145100c60be801f06f619d40188351088e0a040a68133188223ea099c17d0062007c1a88281029a0dec33a813124aa1dcc099414d86b2175c14784b7033e245415d403186f619d400f8031029a21844488323134e10c431d91be829b05f400f8a83032a04c41ac814d003631640b487d50f9a0d2473a414d803e00c4541914f02fa01941bd8677055211540a681b9095206820a6c01f00622a0c8a7817d032a01941bd8675029a0a24142922d218d05368a7922f029a0ac42548ef080630dec33a801f0262495401886e5026500c600f837b0cee19d40be82c90aae23940189235092d00c600f922f02fa492492a837b0cea19dc1ac80310592155c47282b10c1a0a1414786df06fd0b260188065229e0b2491a838c8593453c032860721ce0e3215dc7f5126d056e0ad89ea82b30564531417d803e05f44c28379212a221c1fb855882fb007c098925505920f1430c85c50267006c62c85c7103a04cc3ea91990be60d0c1ea832b236a0efc15d817d13850efe67f83bf1cc90f567388d03077f12741df43c58da600c2164c01f0da6184c00f8ec706f22344855844712663adc16443bf93e602ac5e2437f868a29345078847134504ce0998a0e852b0a14424413394aa29844d18a51145628bc0998a4c84f32d045fa88c9180105f659f8af516762cd45a0826f093a02ac72080c719f505a65c48b9114862a345848b9716fe2cc45ce850d048e1c320adcbd716262f7452788c9166d05663418a428063006c3ff401f803e05f41be837f0062056415185c50d6e06ec70541598cee226c2e2815925121562018c37f003e05f4018889b0a7605a4846815a82d30a8c0b4917102e209e42a68c5884f349240cf8db50f92205a0b8c07111fe46f2018c01f02fa00c40adc68f23f500c61bf801f02fa382c85b837d0cee159c1ac8ecf211a12c48b8815b12a619ec01891fb1fa60a9c0b888170d06298a0b8ca47115a060a018c67b22e20d647678071123246bc1538279148600c449f8a2b07d605c20adc15b246109e644f89530cf615340c1ce671aba36d47298c7b077e3a22018ca2f13862cd453c80ab07a9007e04f8031003e027406f80e9204e) (ReplayFast.packedGroup 6 0x135c07380f71632009458781bf0346030c5d38de886d32c5458e8b0d088a28ac2ed83e11bde3a621b0cefd1a96135a0c5c55703150d7e1968ce90f490d2e2628eed03550d2607280e307e90cce081876e865b138c25f8804864f11742774323813244ca18bc6c50eb214d4278856d08d504d67af8134861f03d4071835e85fb03e47d9426784ce115217dcc431bd211a46f242f59a1230542348d0c85d739242788e5085670e8415942b182a60ac44508484856325fc1588a4c85c708cc18e8658817b02f40fb42db87722a5a166cbb90a7a2f720f9c4c724bd02f60f983ad017907b64bb81ec859348d42b342b394b62ba41d48b9085630ebc56b42a39a9616c211ac23510050a865cb83b5132d0a764d185cf13f50a6e1e18848850327f409e8bde84f72f7409e89fa84f304f452741ef84f207bc5064279848e093450e42678fba1eca132c24d14f1097e3ee842284b71a0c60142598a1214f43c542458b3e22ea069d15509bd02f61db8a1a811b006c622808d0a7605d42c0858e811b05d444281750b3e034c122801b0aae019430a80bd011a0d5c6a582e281a7034c122c2451d49034e00d83590c2a05d42cf82591dc2098c12285590c2a160425e845b1c4e39d47518ea71fc63e7427380d303c6438c63d829d18a909660ba82538b02164a122c59f0d6107d60fa8d81041637b20fac203040e36ca0e0c0391f3d05d600f8b11003e05d42ee85cb03821a045ca4187867a21820bac1f5048a0d8c0e08187003618540ba867f0d0215e484291d3049a0fb45ca4175848a070412c85d100f2094c0ba42598382158a122c1c10ae107d644e81c1830e311400d4199849a23d20c3c59f003e1a043788b11030e01640cc867f1d9e070444e8a4111f22e520e0c01b04c608ec31d820904ce017c0318c3503820d8c1f68b6d03ea2de20e0cafb03ea2bf20ccc01b00b22aa433f8ac9187e098c7878a1502922b1476788d5038244920c3c9ad030e26b402c823b13760d8c1f689d0830f0e6c1d9892082c71e3c0b14059828e066402c868116b9016600f8681028e06644e78ac316ee006c1d08245150a096c0c3825900b1096e37283a684b3094c4b54245828e06644e783a105b202ac00d84c7139e184431d8c4d16022b0c5bb896b026e0574002922f1985061e5b58245030d016602c8b2884af105c2904253826e151c4614199807a1a040cc825715f2007c55d824906c60fb45af41998d02095c2f2825904ae179400f8abf03322af41298a83157109661248e2684af00f45638257028e2d1212bc68104ae0dbc00d81470cfe2904308863b146e066451a90ab04b213243734259933a0e545028c4d1449095e340801f1429094e3408abf158a150c4d888ee84a304ec1d541df8b3e077a03cc68100f1093e19387208497043c365422f865a159210fc36306ca28820fac53f030d016646f816900b20094038811f131212ca0f7c24914d9077e2098064839f0c6c80041b98492073a0dbc67f045d065e0828bb28327007c6f7418f80560f9a0c3c13d19e219c20a6c735029905f609e910d245105de31d923081630414058417187ba0b2c150416991be0174149415b859a0f34097803a82b33b1c102414b978202ac54d41479d8e006a0a2c20b0f0504c69188651059e03e48b040938126285a06dca310d062922069cf450cee19d47a784de819f28143408a0e807b24d48ee402d934629340558a0e803f007c016908b003e034c0be8259005a094c067803d089a15bc0c785ff0ace31c492480db02a2412a06dc01f189e15bc2b39025003621140328c591451034e01e801f07b621fc06980cf003600f400f802d036e0f6c77f80db054638dc0b391e704f620a490e92490996134491a8c591c22130a069c03d01a6007c1ed887e81a7007c01681b7007a05f415186e9019e0f6c06d8e3723ce20a43129197120e202a067c03d005a007c1ed80d30c2e229c0988259019d04c602c8a9281a700b400f83db114e007c1ed803d10fe034c3088673003e00b401e817d07b6036c92d860f095e48d4016801f07b600f49248359036e0a8c0b386e9124a05c42c785250aae0e0c0328187054e0e4c41c8177126a24da069c01f005a0f6c86940cf803e0f6c92d83d10cf6182201ec02d003e0f6c01e857303dd03267888196807b033c00d817d04b6097c00f8c4f005a0f6c78990b704ae24948698619007a0d64064884507060a9c1bf8a6314be174c52540cf803e313c016817d04be095c368409397f22e745fc815a80672f1c5f8849d17f900b600f83db00660dec2bd802d191e311c789809302d100b6019802d019e007c2c183db0d2a006c60640cf803e0f6c0198e17005a0dec11d80cf05ea185c17e83d70036067482581310296316471880d324920acc607825081a729845268a5b149e176452a40cf803e0f6c019857b005a0dec62786e902d2051c78a809383ae164a016c01f07b600cc016857b224d00b600f803313c6007c1ed803306f605a48e486ff04b60d6485f80d3124a385c30985af00361f6c62c81df028a0f441f88159005a0a9c5fc8ef71c7e368c07380cf0b7e1924049414585a23c447614033803e0f6c0198edb0326007c1ed81690c9e06e40a282371dfd06e693f801e8327007c01983db1309061e032800708a628a20beceff003d05a6825801e828b))) (q (q (ReplayFast.packedGroup 6 0x1a0c5f6417781da18a456840ed80362e6c58f83eb168100c68f987271e4e1cec832803120dd02ae285813d202101ee10b817713f6007c5768347003e2bb455182a5172e007c0768bdd15da2a8c0bb89fb04f60ddc396872f0e2e1bac0558bc9110e14ec03d40ab815603bc1fd81d480f71a4c5cb817713f609ec2ab8997177208740cd807b14bd03b65cb86831806007c5768aa302ee27ec0be80ed043a265a076c17713f609ec1bb872f0dd603b45e4861b0af226f20bec01f15da0a94551417782ee2cfc8e4827b02ee2cfc1ef8b970d06300c2bd9127003e2bb45fd817d15460934131899717d22c740b589de82ef05dc10bcb9702fa096a0bbcb9704b6297c00f8aed04f605dc5fd8e251f0a1cb438b8aa3172e0e348c88c01056a21220bbcaa3003e2bb41b2827b172e0aec52f838d13ce300439381770e760ad476a8b1c82fb2fa400f8aed163a0d8c30e817d07ba42ac5ee827b1352265a0bec17d172e2cfc1f58b1c82fb187410b825717ba05f430e827b1222189c15083dd059a27ec00f863b0c820fcc5768c01163a317409e92290e5a1cbc07487370f1e14ec8ba8f3117f622bc5f942cd9222208a150c25717ba0da459f827b059e2fa212bc61d04f615dc8428b3f14162bb4647825713f505f630e8c8f02fa2f742bb90850542224c57642a1967e27ec13d825784ae1c9c1a38f8884af1cec7c3819d0346382c5f9417d84ae2ee464789fb003e2bb41508b3f07ba187413d90d304fe2fcc5e4850b082205f2150c13d0a2e09ec8f9872f0f1e2fa4166915284af2a0c5ee82a117f6323c4fd8a5f0c3a198c19e835321a62fcc2858369172e09ec124813d06ee1cbc394878f0e96095c1fe894f17910d4e13d8352854309ec46c8bdd05420d4e1f083dd17d22bb459f82cfa2ee265a150cc8f13f623645ee89110b52008485083550c3a09ec8698bf30a16449c2bc8bc906f2030c167801f15da05f60be8b1c84f70a8452f42178cba0d4c13d8b3f172e244400f8c8f15da27ec3898c5d163a19f410b8e0b17e6068c1a388c484f718741ee90ab17ba0dc4073827f21a6385c5e48bf313f6142c00f814915da37bc600802b04f6127458e817d1d3a355420682c1174d0dc6488837118ba0fcc33e43718c3a197a1b4c01f15d90d1e09b8996854b090c52f428d9d520dc46db41699256023445040e9803e03a20a5cd111d4631ec7538489007e139c05840e98b1e19cc0a5828d01d216c4032414b851a05a42ca88870b1e15ec0a5805906d203a493a856f109a20940318905086e101c33080051af235d46178d7b1ae639f41e384c1102a3152146c5950b1e03a42bd88870296016493a884d051a018c23d428d8b2a221c2c7857b029603a402c927508dd05a6426858f0af603a40b489af18ae2b320b4c6b913b204dc4ba414b851a08ec074858f0ade15ec42688870296167c3058169054a27845e28bc10a1604f429087910e6220f41bb42a582d2213444380e90296167c305828d0476163c2bd88a105490ac64e0813d16250a9615282b104ae199486085aa85632e9415887c30e620dd41b18b12856323bc5ee42a58f1a1e443df8731214505a60a580e90b1e15bc426888715ca2b5c56f8ad302d2142c12b878d0f7e23bc576414b851a03a42c7856f0af6213444385950436052c57489b915ca2b5c56f8ad30a1610440b4913d068e29ba0b4c84d0b1e15ec450414b909a0a3411d80e90b1e15bc2bd8887054a2284146823b01d2163c2bd884d110e165410d814b110e21342c780e9073e0a3411d857b0b2a086c1588ba113ba054c0b483770e5e1bac0ea84c51aad0ac6443884d0b1e15bc074839f074e0a3420882b10f223cc42a5897e874f2f5c5e28411175d0e7e14680e90b1e15bc2bd884d073e2f5c4f98baf027a0ac43c885230a96264a1cfc84d051a03a42c7857b110e1654450823b0af6086c158879123c2052e4f58ba524da0ddc39786eb03aa052c1a3c25d24ea11ea158c23b0e620ddc1ba83630f290a9630589f717e22f6c285813d0a421e44398837506c62c6a146c887109a163c2bd80e9051a37bc1a3428d8b1e19cc2d940e98b1e19cc331858f0ade221c426857b01d20a942498ee702a6016419e85ed093201dc7318ef7004644a445082b1090a366c6ae8d51051a351a152c58f0ce6198c443858f0b2a15ec426815301d2016419785ed0daa12344508dc1042237bc0438d411aba3094152893e81d3163c2bd884d110e165442f85ed073e054c7868497080e20c419784fb003a370407482111ea204bc2d443a19d46438c75081971a210e7e42f8f0d09310e6629291de8713026480743859f1a0e141c443958c6212821c9c64d0a050d1e0a9843500b2182c4508d5082e3492c0b88a59170a29ba0b8ca5b14b22a820b4c863205503563108d450596162c0b880d502d10abe2ea834704de0abc573438d86860e321c8c347071b090c43b438388d20dea1c0ca4b1456287c016893f07320bd21bfc25d04aa00ea1bec4e50a0d0dee1e3807e86f33f6c30c8f09096a13e433e4369822a4382146c28d0b46296c9268a4c869f09141ca8ac304862a1201ec03d01190b3e1a790f11a2d06c64d381b0819315ec16783df214e0322167c237059e43948cf863f0c221972164c3dd15ea0f846f7828707ca19dc33a83691dfa115c6a582c908aa) (ReplayFast.packedGroup 6 0x1ae16c819680ab00040248e4703f2316c71f8cf709020424351878503223942025c1050bfa02ba024c0010092116c23a808f18b5012667b804b0092044c62d84c500aa0b6481f86af0f0a201202ac0771bf608bc722811318b6019c2628105012a000403581c510da1a9435787850a06192c02a406b80ee26fc6fd405586b60c4c0358e508093012c62d8e3f19ee037426286a90ed61dfc32b8049112e0b6416e8e0f1caa38ec11b8723066a0b4472585f50d99012e67b8185004201540298e0f1a8e394c2d18117098a012c08981c903f639243a9848f083a146c72741fb898a041468d41c9898a012c03b8dfb0802106c3a787591ca21ec429a816d82ca365a089c4e71ca101de000807718b6044c6cb816d1e06351a0c2c0011ded046e2628296822742dc03b8c5b0002044c6a381850236393a0e1c0010237406c7a28e471bb6351c09281c703f6025c10d811708b6123c7268e531c920bac087806d01ae33dc0288167043239146c2890f1c7e38ec93c825321dd045e000808e822701dc62d80010fc101de03b821b0302351c91785f681c721b472640dfa37602ba06bc4c5237621b205dc491229d02ce2288dda80fb02ec726401989d20e4a006c26d1c9500067268e5109ce0d4c0008e4900fa33dc0598dfb0232047462d8e3f007e006472584c1001a065c19f8c548033046462d803f023a38fc00c8e4d09ce0d4c07e80d70a0231543be88db0d4e195c16c82dd059d035e08e8e3f0232316c04a806d1c9a139c1a980fd01ce038c25e84c5022e391c71d8409062a12d42fa80df1ee21c3c3599157040e035a06fc2dd062a01b416190bd045a383c63880dd0666081c1058ddb025a365a06ecf7f021102ce04a806d1c9a139c1a980fd040202cc125875d01be316c08d80bb1c7d02ce00c8e4d09ce0d4c0898c5b023638fc18c83151c8a38ec06e877f0efa3dcc3b486a70166392c20284c1242a0cc424f85351bb6156c6cb83cf038502ce72680fd01ca181408b80491c1e08dc83583ef05b20f3c0e480b2822f12f426289530812391a089c2011c9a139c1a980fd01ce037c3bf87af0a0212f426084c51c96391c79a916081bf01dc10d835301c63dfc13d8856803301b472684e706a603f472a80df1c7e047408d8dfb18b6044c72584050982140400c877f0efa045c3b483948227395406f8e3f0236316c08e8dfb00da0d4c72680e302260a843fe877f1efe096c42b42a181be38fc08e8dfb0402046c62d8e4d09ce0d4c07e80e70c5a0d2c72381170efe1ebc2808589097a095e2ad9160822f0d4c0718f731efe15d442b82571b2d044e6fd8e55012a39341a9824b01d7193472940df812a01b472684e706a603f4071831b13921dec3db891f0416035e6ed90b51b2d01f60008e4900fa394205dc6551ca5010e62d88db0086383a03ec1171c7e39342738353054204546fd811318b601b472684e706a603f43bd8375022e38fc18c831b1c8a19ec72a40019c9a3944273800100fa392c20580d719ee044c08b8c5b1c7e0c6c18a80dd1caa38ec3bf89531efe02ec26687231c8e236c07540d79ca23934273835301ae1aa43578f7f0f0a037471f811d023637ec62d885706f206046a340d79ca2000403e8e4b0816037c06b8c5b0236046471f8dfb06360c5472a8e3b12a6181425e8f0b00921c642b98e0f1a8e47fc11b8a4481af01f472580d71c9a139c1a980fd074e38fc08e8dfb073e351c0c081cd0d3a215a1d3c40b06a60c6c18a80dd1caa38ec3bf89531efe12f442a833f0cad0e7e03e8e4b01ae3934273835301fa0de434c86a30f561e1428084bd1e6a3b9a0e4c1c91bb50de603b835301c60e7c42b407d9c9a139c1a980e306f21dfc3be8f7f0ed21a9c03e8e3f022e047408d8cf71bf6316c260871910ae351c1cfc6ff0bed01f61a98e4d06320c547228e3b00fa33dc1d38e4702120e7c62d43a78f4a21b42ad855d038a20b46ed439f81ce101c24684528213201c42a407d867a0d4c089811518b637ec72982a7021201f42fb87471a8d0de61a98e4d01fa14042608cf7022e0a8471f40019c9a39442738353000233dc0898117022a38fc1508c5b00ce37ec72684e706a603f43bd83758006247c2fb8371a16e376a001c0670efe1dec7bf8011000601fa06ec35305423932000ce4d1ca2139c1a980fd01ce02540008d9700d2082c3db86bb0ef61ed428084bd098a13047238e4b1dce156c2c3853320b6393a000ce4d1ca2139c1a980fd01ce039406f80011bf604643e88c5b1c7e00fc06e80810d461e14150c8bf1ca503761508c5a801b316c01f80671c7e025472684e706a603f407284c1032e140462a82d905ba1dec46d8e3b123e01ac7cd8ddb079e3912000c0951c9a3944273835301ca086c06e874d0022019c000800d18b6046c71f83711c9613040cb84a105b20b8416e85f51c1e41ac71d437180ce316c4748efc81bb0d4c72680fd01ce1a643bd8501098a13047238e4b20b63bf4727848d18b600fc06e43539c9a0d4c727836988fa394a1a9ce4d01ce0d4c729847320b6391a1a9c45b1c9a0e2c724845d235e391a1a3c4831ca50b3e3918e3a859b485415dc5311ca10a961008e508543201c71f427b9bf6316c12dc5f704af060437f8d46842f0f647c241d58abe3c72097c9071c2600747ea812e833719dc3bb827482fb)) (q (ReplayFast.packedGroup 6 0x20400a80130002215c67b80c100920b0202fc04301760054071830b208614a402f40e38176165202fc15302a2017c77f4061862e3942024c36d1055010e05d8e4f002a004c00080610086134c29385790ade33dc0718e490226012472589051c9a39442ca82eb1caa0414298830b1de6376c0fa8d97103e049c0838c110ef618b4283411381c6392405d8e4f08ca3932071c0430af2149c3398061002a101c071843d0b66394c01381128093000404080150002010c2698cf70176393c00980488087010c726404985760122089cb4702ad021615d85508087021472480bb1c9e0054009800108ca010c3bf8f7f0226392c08b8cf710ae020208bc4cd0581010e0428e490086045c05d8e4f08ca13940298c5b0216140425e849723dd045e00a8446822702ec72784651ee60b32021c5171c9202ec727846509ca004c15d89450aa210ac3cb8e530eb2010c227408580c2000408b8e4d010a33dc01f80bb1c9e004c23f88570d461e140b084c11c96028c27b81131036192c0eb80eb81d639520ebc0011ca622fc71f832f061e03ea0b0c0130176393c23f88570d461e1407f813582261402042c0bb1c9e00540098e4d026a316c085847f03ae1dfc7bf9245010a383c7ba82a6826b02ec2468f690b2d038e05d8e4f002a004c0008121025204ac6cb8ddb00d2025c10180e319ee0b04726817b026a0584367878503ae024462d41d7802a393400082c10176393c085847f001905ee2668e4b09c6004c22d848d18b6394c085800d0efe1dec7bf87b7010a0c4c0bd8e9e81c704a46cb812b1bb602ec727801301c6116c2468c5b10ae040634c86c5121a3942071c1291b2e04ac6ed8203024202ec7278013026a05843648f010de61a7c3ad8dfb1ed2316c1a38856817704040eb80e30176391c0308525080e3eac8f785790c3e1db205dce4d00023c0c62d81130175075e0008015058215e4060810103ae155c29286dc83af000400a82c10af203046298152820300047818c5b1c92038c726838b09ca042c05d8e470a4a040425e850100121dfa080c0bb1c8e042c00a8013000241648f78cf70812215c72586a309821c02071c0150aae007c0a940bb802a004c0b787ed1f522012006c4bd099a003200ac01519ee07848a44015802a452200cc0ff0026215c0e4869e802b006400a8e47038a075c6ed80bb1fca365a05dcc5b1c9a394c101803f01fe004c240819710ae12f426086990d46392c36c87852482156c8b0890509c21f3c72a40198032005472380bb0af6086c2cb4015802a03fc080801918b500560e2800101c6393c0f1801523ee3934724845b09ca035a0f1c1c50026079462d40e3838a00040718d9703c6004c0f2c8591c99078e3f08c5a83931bd4152822081c704d40e281c90d56038a0e4c1c500263c0437a87570956376c0eb8dfa832f215c07f9022830b0c4c07d408398b6004c0418857054e0a247ba8cf6820f1d64362844b002e0582001c201021e004c3bf878100063dfc37a8857010a49140838cf70682383c7ba8e3e80a7014c0c2417b9f220a22004ce530882316c0098f731efe215c03f808519ee002415382890fce13fc1978f9082df000425e84c5058233da09ac5331ca101de00987ed0d461e14196807681033c0c62d40779dfa392a02ac7ed097e100c8c1869a809311b47e4885680871a444c840138026393200ccf951bf5004e02180771bf6000411580131e9e006472480771bf608446cb8e510a6a010c0098c5b071605ec0b78d4705aa3cf41b681530aae2512021c01300ee37ec0248c5b021607646ed81e703d2006472484e500da00047288679040e0154723805d060a135418080c5008638fc17b8f7f0ede38ea02ac01300ee37ec0ec8ddb03c2351c0248c5b1ca2081c0b78d970422010400c838b024a025c7248081026a0154725413580ee37ec00981e903ce19e40248c5b021607846a381d91bb604940e280191c92139403684d105ce04d471d88db121e08bc72240818802042c27280810d6a315431e86a3062612fc8288785177e392c28384f90c5a39520c8c051030901267a780128033004c7a7801300ee37ec00c8d471be6004c03b8dfb0032351c79e82d903c2316c0248e47008a042c03380011b2e394472984e7041608ac10782131bb6391404b81911c7e0a9c18c91c083233dd41778289063e307200ccc5b0092391c23a810b00ee37ec0b78d9702ca42dc01b8ddb1ca648d44418e511c9639542ae84bf0f4a33a400c40558aba0d7a024c01300ee37ec00080491a8e05bc26d8d968093101c0f08f3d045608440bd848b0a4a10ec6f18152802701247238191002603dc0fd8c5b02f6416c67b80771bf6004c1078ddb1ca239240fd838b0322365c29a81c91c9601247238c5b02f605bc6a38525024e084c7228055022603dc0348105012a394c0cb8219038a078c0f2890f094a0a2c71d42199c8a376c0a98351088e3acc38183ef0bea0b1471d41fb8092391c00081f8839313041e4401380ee37ec000801309fa08aa0cbce5509fe193412740138092391c02a81911b2e01a467b810500ee37ec0008f4518b605bc6a3822f1c8a08ac44681c503c607946ed86791ca2049c2738013121e392c71d860306520bc41e982d2832301dc26d8dfa822f1c9462d4109865e13e47ea40dd8902394a02ac0551ca5) (ReplayFast.packedGroup 6 0x2ea40714063802a351c00983ff0812102c7238e490a36117c29880d0808b01140258dfa808b126c03180451ca1018e031806b1c8e13dc72780151a8e393400b84c50396376c02b8d971ca204142738533021901ae00088b080c7392400a8d471c9a005c0e58ddb00ae365c00a8d4700263944272820b0181015e107812d1c86163a025c0151a8e073400b404598b603fc00cce4f1c9600546a38c5b0082004c726847f09ce01fc40d86990eb200d400c8e4710a6011472440359c9613e407540199c9e393462d847f09ce004c00a8d47008201fc35187850a0212f48b0855b18b6393c726847f002a351c009804100fe1a6436281731b2e006435187850f56139c01a8e490a62161201ac0771ca5006600a8d47042208540598dfa802f00546a380131c9a012c00b8019024a376c04f805700c601ac62d80351c7e394c15384810caa02b44d08a4905b20b748208e3b084207c47d1403580d6005c025803505b2021422d838b080e3b74229408580d600d416c8c5b002e015c03180151a8e00640928ddb013e048c6cb800b0242012c7268105008e004c000819710ae13047bf8e4b18c608dc7288e3b09ce049c6fd8109136e3954722820d071101ae00b805700c600546a380190246365c0928ddb042a012c72680470002394c045845b010a193432a8e551c7e08e41978e4b00d60d6a042ce4d002e000402b80630116123472484911c9e3be40b08dfa80af012c05280011c1e015c16c82df05c22dec71f4057802a351c0238017010a015c0098ef91bf60a944894085809604ac06f803598b6005c02580130fe2116c1c5840705fa114a00cc0170096393400a8d47008e004c00c8e4f006a1024048808518b6065c42b87f1097a1a6c35f81410a2e041c06f8063092e10da083c0151a8e011c0098e4d002e006472780350122021462d88570d361afc09f836f0282145c3f882d9032e12f4025902501be018c13481071c7e0b747d18e3a820f184c00091b281bf0b64052800102562dec16f4085802e0004458808481bb10241128ee6810b393400c8e4f006a024400a8d47008e004c72480dd02821b0c3ce808481bb392400c8e4f0576393401a80170812037425e85171ca6238c06f864d0caa395471f84f9096a3c3476340df9c9a392427280191c9e00d404881050026141c3bf87990cda154a06ece4d1c92139400c8e4f006a024408280151a8e011c06f409188ca041c72440358032393c00b8e4d002a351c02380130002392c260803518b6037422d809081bb00546a380471c9a392c2608105015e1abc3c2826c806b11fc0cb40199c9a00546a380470026046c62d80191c96130406e81968033046c62d80171c9a041400a8d47008e029400981511c920e2c1c181970fe21a6434d84bd05b21b1436c86bf0282145c00c8dfb1ca211ac6cb8165216e00d47ec8ddb040e069c70583bd0252222a08dcf45002f393400a8d47008e004c723886d0d521b0400b845d1c92046c0a085170085005e7268e4710da1aa43608013002a351c02380170a2e146408d813f0262010c724413190da1aa43a98f730d4a131404a806d02ae10040d5841b0d0a09042e483671eed046e00a8d47024604941b88d96802f21b435486c1020a011c08d80170281012e7268105002a351c02380130262393c0258e4708e2146c436811b0d52005c0bf404b8262393c3258e4d002a351c023816f1c9613042718369009505be0b784070262393c3258e4d002a351c0238013020e3944273804b103612f462d8ee700ae1234112416f826200546a380471c9a39242728e4f0c96004c000881b03f2316a0b0c1050026119c0e4878082af13940b041318262192c7268105002a351c02381571c92123c77e8e4b0982138c05786af0f0a14120abc64b1c9a00546a3804709ca055c7238161898a117402541578262000424880908263192c7268105002a351c023801318b62164723813110ae065c35184c10f0a392c0a8837d1c9105462458efc8263393406e8c5a8257316c70780131c7e236c8414129920a04c2093c0151a8e073400c41179e02044e2358e50821b025400a8d4700260004091820b1ece3a0418986c7003a1a9c38c8dfa820f116c77e4101840e3942071c013065e0cec71f8e45021a3f2a060c1230a6a30ac23540bb90a643ac7fc40538a6a42dc6cb40438002010c4588043080e393400a8d470026316c020810b00a6114c07b84e11ca6120440c8076810312f4260843700ba33da029ce4d18b6042c00a8d470082004c22d848b00fe394c34c86a30d8a1e14029807709c23fda03bc0270002141c45f864d1c7e069472a40539c9e00546a38e510b2a05cc1088d968087010c7238e4d0002014c62d805f891e023a029c013009248d472540498fda3ea419640438086365c00a8d471c8e393c28d80131ca214cc4c04043808608447e88e471c9a316c022c49900ed010e3158dfb1c8e393c00a8d470a3600546a38013216e24a40e38dda802b005405d80431c8e01146cb81291c9a05bc0248e5f18b605843c98cf6809315dc47340458086391c05d8e4f002a004c024812b1bb6017c0298c5b008a0404041405f8086391c05d8e4f08ee394a024c0431c8e02ec72780010092116c23c91f718b50126728805f1bb602ec7278013000214cc48686cf1e021e7434f85510a2e)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c103855d0216478a006c0091bf63f3c005ce491b2e480c008800d002a351c6cb81230006392c724840509d601b40048dfb0136005c90a800b0d8e1da435388730942156c2fa8e510aba376c00c81c503b233dc02380af020602d43448e3f05b208b415c8d151c7500660048dfb041e116c23081bc801739246cb80151a8e048c0054017802a351c0918013022e1d7a008cd971c92000c72580151a8e004c62d8041002e0e2c0089214802f48146cb400d9b2e003472640118ebe1d8c78086a300523a02006c4bd0006392c0048dfb098212fc67b8e4700ba1d9c3b081c51bb6080c00a8d470246000c725800d0d8e1b6c0d4855d1ca1003600a8d4702463924005c0130225002600980011ca20804726804b021e33dc0068e47001612f482c81c504421bcc00c8e4d009633dc0068e470002002c25e905900ba03141f280090006392c2038081087215fc852400b809633dc004801100ce002a008ce511c9a043c0018e4b09da080404d8013002e004434686ef1fad005e0258cf7001a391c0048e511c9a043c0018e4b09da080400980171b2e00d400c8ff11caa0c6c1908e3f1c7601443a0864b038a14147178220803300240258cf71c9200648aa838a8033000c72584051efe3dcc726810f002a351c009806f0032319c62d4035809633dc0068e471ca239340878201000600546a3801300021bcc11081c5038e134c6ed85671cd9005e7288e4d021e080400980351c7e011432580511caa005c36486f31fad005e00a8d470246003472380091ca2004c00b40518626012c67b8001064238ec177835c808b00546a38123001a391c0048e511c9a043c0018e4b09da004c282877f0d9211ac6a58e48806b00546a38123001a391c0048e511c9a043c0018e4b09da080404d8013039e395403e85050efe1b2400bc46b1fe23922006c009009633dc72680031c96004c024800a80133944726810f0006392c27680151a8e004c22d80091c920034723804d080612fc024850118b61dfc2478753241a393a006c0091c92116c0258cf71ca2393410080031c96026c00a8d470002122c2468e4f18b6019c00b817b0069002622d804b19ee3944726810f0402000c7258013000210140228e470012393c298806f0ebe3dcc37a800c808b000c72584051ca2393408784ed002612fc024850118b61dfc00c8f7300dd002622d804b19ee3944726810f0402004c000849100121bcc006c77f001a088201ac1c520b1006672880150a62014c29a80451c9d005e020815f1f0223ca006c1c5001a4162005d15518b5000e00b8dfb0006012c67b4003802e37ec72882011c9a01440e280571c9a005c6fd8e5109ce0064724810f097a002c01a8efd0a02123c0018c5a80a3005c6fd810f00260144110401980ae393400c8e4708ba139400b8dfb021e12f400a8d47002639440288201044214040e3877f1bb63dcc02987b080af005c6fd8e4d021e006472380131ca208040288221044607147318c5b08ea000c3bc40518032391c00580130de63dfc3f68c5b00a239242478efc80a31bbc01a80130032391c3798f7f0fda316c7b98e51002e37ec00580150f62014c18b80458386365a01ac0191c8e116c22e8efd1c91005e7268017246a392200bc0130032391c01a8c5b0fda1a8c3c286990eb23dfc0858067002e33dc0d580451b2e059482382110042376c04b810109ca006472380a300021d7418980fb09f239541c4862d063638ec1938e3f097a43ba022c04300260064723803518b61fb434c86c50225010e00a8d470242048c0b64035802e064467b4017802a351c01a8ddb0396005a01ac00b208e365c728820b002a351c0918069012a0064723804d002600047268017020a071401a84e71c9213dc77e801d08b6123c1898f3f010500d622e84e508d614d436787632019006600580151a8e004c00c8cf702a239247268017020a07340e58dfb1bb63bd462d838b06f61a6482380611b2d0066005805d0002133406190ff081215ec4a88aea801700540228cf70032014402b800b1c8e133424680dc8017010c0e280190016376c7288207002a351c092804519ee393c0098ff90d7a1b140b98d971c9a0d3401a404380ae011467b801900a2005400080c3099a14bc0214057808a33dc00c80511ca2393c00a8d47000239242988057018612f42668e4d1c8e1ec4933920e80af39447278e490a620bac00a8d470016376c092804519ee004c0e280bb1c8e13340bc855b1ca6241427f898c8033394424d80191c9900d639c8dfa801f0f94822400b9ca239340228cf71c9e126c00a8d470026006402b808503b237ec1008063021e088437986f70d921e140b98d97042a04b40058e47099a02443fe80350146000407d80770969002e08780130402088437b87850de61b0437780a3093600546a3800108e2128c3fe800b001e00d40c28010810b011467b849b1c9a006473184cf0b1d015e0228cf70936393400c8e4f09ce00546a38013038a398c25e84cd1c8e013428d847100ae14043bf87530f3210740ba855480af3934727804519ee071424d80191cc613347238471002a351c02684bd0df6139c0ce8013019a032c08781111bf638fc02b82ef1eea365c71d8e0f0a6608c40a28809056d006662d810b003101de2fa831300a2373c01d82d9058e08b41048e3b0586) (ReplayFast.packedGroup 6 0x357200cc3a3003101b62e78343048e0752029c05309b901ae49f8681126d015e02b8a40805f4a040174069872e0aba033c3a90719018e32581f280c31744425405f81d249f202ec57115e1016e30885ba80af1a045314055977a014e010806480a312740d191ed11023e240ff872d0e4e1cbc3ec8f270e761bac76b856120de074c33285130a2a0af415f80a9014e17e427a8f52809f4964000402f805e0352021d05b06ad00d647a85d0800747ec00188b70ade163c2b78567246a000c00f91ff1f2a14ec0c981530732155c02182e50342051c4a28b0d15a625f44ee863916a900b608280d6801b007c89b40058d023de2001c003187e006c2b7801f00f60014109802d001a159c015923507ea0cdc0c99221000100b60028213003e000c61f801b223215bc320833b1046319443483f50232064c06c856b0506000445090b700a50036109801f187e006c2b785671c1600ac91a90b721660d2463783f501f208ac02a8193191e0a343458a9c800b007c0018c3f223215bc33e80050c82190c2b38e0b044e00ac0dd803710c212d2001c003223215bc006867d0ace382c85b820f005a03c40ee9249070a006c154402d801a382c85b867d0ade159c75784f9246a000c01680e5023219240c9908d096206845418283092a20c4028400d800600b42b78213001a039407380fd0452046408a8349209a059c2b7855b003e064c02d85671c1648d485983cb156a19e402b90710c46006c4598035114202546ab8d491a9a348c6ad8d531abe13a4027405b803e19244bd800a809f0c5410588c0801b084c88c800d009e0cec27c83f5108208aa006c213000600b42b7801f0ace382c859800d01f208ac02a805702aa44fc18381c10969015e00f800a801b382c88c800d01f500b688c800505fa21a2002c11d0ade19f4197856709f200b2001c56f0042000c08e8005214a0f74637867d065e2544483802c800b18bc47840038ade159c001867d1c1642cc9188213001a001408c822b03b626144da84b4800b000c33e82131c160034002805583b214e2002c0030cfa382c8599231001a00146658070801b03e448381b518310016001801f0ade163c33e8e0b216648c400d90b7246a156400281b5183203e45038494800b064c48388a1006a281c6ab8d491a9a348c6ad8d53031a3542001c021223213e47578003044e1924258860108b200b408c81150ade003455a858f01fa17d40c98055028e43ec00080050326007c01081b70aae0a9c1ab80da800b348c6ad820b000a355c6a48d4d1ab6139c16e82e280ab19ec00f81930ade003433c908d0042015402b88a10126353202bc01f0aae0a0c153838080ab008418382350002014c450855705920e141ab8f6480a735346128d2305220d12016c01d1c15000e2b780e501ea000c4a8822a800713e40728e0b0c8e48d400f8339067603d40108eaf0c4e126c02984b515b6000c02a83d08007067400d807b003e00840c985b5003608ec01680030b3a17e456887d70e561a0c5658f851661015679c85b680a73d844c2405191b6064c9248182809718d457a404981e241c2022cbe701c22942021c56900e21c147f94021804215bc02585928043012c0108044807f1b9400d402d80363f9c0768f7b1681009e8c485b280431864850804900423c347a2909a8043012c02885e72292064c30c86e521420084063864b08b6196c1978027007e00b400f815311423092016c64b0dca012c028845b2142186432d832f032645242f38021018e009c016801f006900b632586e50096014422d90a10c32196c19781932292179c0108027005a0a6413e8000807f31ec7028d110086060400f81531ab9009e0a3820507d23c347518c7b1cce3814753810f0ffa019c27382010ef60c8c87d80008043116c32582d906aa378c0a98021028e081402d8f0d0742222c0a540219bc6054c16c864b1142356c6ab8d5d09ce009c2d48021006e030c77b84b9006a30946aa803f098202c2028c04b0d6d01361588aae8097186402589e50cc616348d18f2505f24292025c619009303a432d404785ea0bec0e58c9c808b16541868592808725fc8c0892e8063068c0184041937227f44fb89c124ae268a01dd22f035900d64508958805f047c12a825d250612c401d4029881a09c200cc26f0001005e9378954802b27bc22289dc80271be48818eba801b42dc2b4400b801619fc005800d098d00462bc857b00b100366f7800d03de098c713400d94ae002e1ac809304c605c46f78e1a8013087c1b940039c3e3a22000c0091bf6005c25e80111c8e002c0068e4d0006392c2608cf70ece101c02e80130002316c22d80151a8e0104085807f0d361afc0e287611bb604940a08517155610f200bc0130002316c006845b002a351c0208e4d021601fc3518785026900460088e4f001a116c00a8d470002316c02080031c96004c28d80551c990046006800118b6002c0018e4b0026122c72680491c8d003672680031c960034723800118b6004c024400d9a96002a000c00b00d600047278e4d0006392c00a8d470026391c026840308e212fc28d84190e9e1d543a6879b10de17d472982050aa90006005800100bd002e00680091bf6002c00a800102ca00bc097400d801237ec00580031c9600546a38013038a003462d80410086411c6ed8e511c9a)) (q (ReplayFast.packedGroup 6 0x11458a4009803600240018e310132007c012927700c6006c03d80b100061724026836317b23d247bb8727082e09343d0804101422f2a020c01b003e2214020404d80360a3a012c01b00f6002405880031c62026400f804d0af2020c0128623210a3b64143813d00de019400b809501c24044521406f96362fc40558b9080cb000c00d84150b9a20fc896878717b247aa012c0990006006c7188009009a020c03d80b1003e0094032806f082a17347a4836323d6096458a406f96362f9c1598363011d0096026801b000638c400480990106009458d80b517cd009604c8003003638c4004804d010601ec058802523d62a948e68b9a804b0264001845b002e013400d8e31001201ec0588083004a01bc2068075235a021462c813b101a103c132406f84fe186c00d80091de2022c0f5806e811721ac13f801f031d020e00d807b0162007c5578ae100ba3f9c565827f009e29bc04183e700ea10343f9886a810746b455b8013010901d6443853b0a3a020c3c6404d803601ec00480b1000638c404c801f009a2abc5708ae915ca49ac02e8fe715ae12740278a6f05562adc04280750a821e343c380b90eea4414056404f80f618746f780a9009d013600d800300f600240588e310132007c04b804d180a2ffc5908bed17ee0b6c5e6846306c61274942808b02861fac81785bd0299013600d800901662c6c0268249145502ce647801b000601ec00480b11c62026400f8bd90e4e01066f7922913ee0a740204097803601ec00480b1000638c400f81711bde3654026c01b01322c545848251010900965ff8b21173a473455340098012007c010804d00b9002600f80250166025c93b8985000638c403d801f00122c6453a823f050e0f741588095961237bc1fc8af4801316741b18bd90fd61fa439387c70fb218dc8a0849b0e3a002454e839d1521002614383dd1bde025400440978042007c8f58fe7154a025c53040b381662fac04c91eb003e3f9c05ad1a9010902ce0018e3100f6007c0598aaf15ca2b5c0cf8a1e81671674001828f06c61fac3f487c70fb218dc1929140814316741b180a0804b007c93b8025051d02863f486830fb202848a04025942201ec03480250133026401091cf013200848e540998006007c04c807b1c622b7c5898bdb01c2293a058c5990b3a2ff2057c83b010902b64fb89b913de322c4e0402d805a0d5a054caaf04de287a053cb790d0201ea04cc68116e6473c51a8afb16e6064c04c861d00422dac5b68175104206e455e409980422dcc00f89c71579014630f91d4801f003c02840539d9e014a046c3f9026e021200bc099011a005c5fb407f804202fa00bc099011a00840328bf115062f5c03d8be5003e2b9452a807f0f821e3c41d80171711028e340802117010236046801f015e029c0518681164d028e00f80bd06ca1a045c08b8307da092451c408d814602bc04f801b003e02f414a808d0151028e05180ad015f008404f40ad813e006c00f861104c638b402c40a995c62c5c5f7802314a5029e3408ac08147006c0a4809f8d022e1a04dc26f046a000204cc67f0d062e22047c9a9010900b668c808f02323a8c8aa8d111d3213948a791af1aba3a445148c230059025e026807b0baa0e5c0118709050a48b481981551d1205dc755404d80f6015c59080230e1248b433e404b93ea0134025409584f2287a045c01f0122321c285878f0116017460280950fde2c8204ac59d00f5022e0488c870f1a1f64341808b1735024686b8b888117450403d408983263c82042c973002f007c00b86831336000c0108993132a26444ad850d00f6038449f40838fb21d0a040cf851306445203fc5cf2091003e03f8681001d00be0178c32801f01fc007867f1195003e041807f010220d42bd8021117a007c43c801b112a02140078864810b025404c88511fc2427a041c07f112a0e944274081838a01fc0ba8021117901fe04088d300fe210c04b809501061ea437681d1043a20ba03fc57b010a1c4439d87d300fe22a41ef8089123a0084853890b20d2245a044c68311a50216042887511a6025404c9079123a0084485913b10b902164698c8f0d062472041c09701362eb447e407f90fa01fa040c003120501fe00f888e80fb185c81e406b89b61642029c28506560c22023c1532196221482f4025a35201aa011c26f072e000200ec675207a22d40c9801d0aae49d4483802308a6009401083571779009648392750326114c0d040238cea007481e867723e21f742d081c0803b19d481e8e13120e0f7400e8e0b0cea40f41ee89071c26007433b91f100fa011c0cd905700b22ab445a855703260a1c0298023023a01fc0128453011e0b9203fc1930aae241c044852d0fba01fa011c1930aae241c709830705ae008c01c808900ff114c1724047950619d481e808100fa0f744838e13003a415c0cd80591fde011a029c8e100a62eec5698b3317422ebc09b8050808f19d481e819b07ba064c143807f071e14940238286810319dc77a858e80ff194c5998baf0346379a03ec675207a241c33b91f1032601f4541825f1202114c25d905d085e068203ec11505824164296401d803a487c08e883280ef09ac038c5771f4101be2bc8593031601bc001861b04fe42a44308c4513ca09d417f8f2480df007c924806f110a002a037c19302d2) (ReplayFast.packedGroup 6 0x235c0204017809e1a0c02c4013802e004a047c01702f9021600b8084811b005c54c407b802e01ea045c01702e1021e00b82c88107005c577407d802e024a03cc017031101de00b88ce80eb005c5f64071802e2ce2037c01715c101b600b8b3080d7005c5ce4065802e2c3a031c01715ad016e00b8bc280b3005c5b2404f802e2f32026c01713c1012e00b89fe8093005c5654047802e2c22022c017154d010e00b8a8c8083005c59a403f802e29e201ec01715e900ee00b8a748073005c5904037802e275a01ac017153900ce00b8a6e8063005c521402f802e2702016c0171112278c0094029802e2e6c00b801f1fce0c4401489fd163e00b45ef828124521cbc3c78003002a3cc48f0853b21b2005c0108013082e221c5e5402d802e007c7f38b1f062200b40018577002a2fac2868683180a00843d38013154a4734058807a805b005c00f8fe7168200a44fe8003011a0052014c0171736005c0148017006200b45a0801f1fce064c0178aa5002609347c287270e66021400b8b4117d61be458f4031802e2e6a017c017191e4682016c017173600b4009802f16ae3182017c017234100b600b80298042436200bc0170009009e1428709249d007600e86b6802f2a0c00b4013810a007c574801313ee2e4410e8a2716362f9c0ae802d055a01c45ed4013981a007c0018013167a009c8d6802b17ce00cc2bd83df010a289c58d803b01e5004e014806317fe2c6c5f38b9107d62a84042801f15d2004c37c8bfd0e6a1cf414d402d827236f42a086d68053323c606402797221a0c5ff86111c5900960048292803309341bb401196fe259c008801916ed004603b80108033051c51b8afd014e3b3c00c40118022007c55f401196fe00440c9802516fa323c63080a715022c942e58198804b19fc5bf401b80060052008c011004201e200bc0290366005c00f8031005a006c3098027004900b63ee85a0804b00942bb80170036184c018801f10ce005c017801b0c2600b40c980392502184c2bb852d0a5600d40b5815b215500d602a80f7008500b600b801b0326209c30980550a4a0a8c1c74025802e006c9408031005200940c9801f00aa17a401a803700aa00f477e802c807b01543289165005900d612e837f029e1682018c031002e006c0178029003e00d4212843304c2005c0148613046e00e600188b8806b005c413801a806301f400d402f91d6005a014c147002d009601080178d02001400b81750cd6015400b81750bc6006c5e9819313da00f433887f90f761ca40148413004900a657c8abb213e29f2012c2450b59005e3408b01003e2b0c1b18055002e2a140188b76802f00445e9801a802b00541398024802b00540148025000a15fc00d90a707be18ec37e801708b6064c02d802f10920a1406480010b821a0400a8029000a1bf4891402f8052028c0124029809600960128015191e0242012c01f15ca00bc59d802517e22a7c1268029178a005c2098035084e173403d4035803e07da017c015004a2fc400b8be5010a15146308090805300a459d8091003e064c00a8885153e2b9400b802117e2093401c8f84805300542c189e317e1005600a802f0109005600b8193002a00142bb8029026e00bc5c4821d006a2f942a280910f4e22aa01ac02f006a2fc400a8029026e064c54f824d06ee00e639687bf215a01ea01ac025005f05d43408b8100424352014c01f15821a0457240258042024200ac8a3139900460ba803f098d002604e80b7212206bc0244005803e002400a800500222f4c0ba86810ae200845614011800a005400f8011004215c2008c005002a007c2b88005001a0024001801f0c76212430886071fbe098c0d8801100b212cc85380390e91001600f80151596009457480210009009600a801f1596001403d801f009e00ba006c0150012007c34a802500f600a4574800d0c76212431982ed005f29bc56580a9143e37bc036402980420032012c009002a007c6228570802b002404c8003003e005401286950052008401785a50082011401a823b02b2162c20680470ff21e24643804b8cfe027a023c6710cfe0b6a01ac89f113a0e6c01a40458d2a10a41fb85eb06061ada020c53b0a921d4421483f7060617aa017c01f0006026400a8029004200ba014c025002a00f43e580150132009401e868100522c02018c3b1147500960128015001202640208bd300b208ec0184041804a005404c801f0d020d3c018c6810062010457c8afd070e2c0a020c68107360d8c8b583ed0e5e2d7c0b180a680632c045bb80298e1625aa012c01500120264001801f0042184c0a3823b006238b4020867f0ba2009425382db0a3a00a447a4041802a008425b4031802a008404c8003003e00be2b1867f0d0212dc44e813d05b6443c5c340258f221cc48b5889c802b000c0228009004a184c718807b0132007c09980310776209c7638027081a233411d8fa3047e00bc0c9804b0e5e1e3c41f851d027a0ac41b580150d42268a018c009004a3b1c001845b002e011400480250c26007c4138027119a3e8c020802f0326002401286131c2e08ec04c801f00961cbc3c78031015e2ce2018c6131c2e01ec01889c10136268a022c025186200942bc8009003e02142ac806b0c263b1c2dc8047010d01061798fa2804b002437282a9013202d40018e3100f6))) (q (q (ReplayFast.packedGroup 5 0x8e03d8089002604cc46c8023010d009630b90ab0009002e0058001077a0074309801b1d8e209c468825701f2191460c9148803b007c016400b80020ef400f800307ce002c01e80728003000402680250082064c001801f003a011402e80570486009c02580ef0e2a1cac03c8376804f007403d800300ae007c02e8039004e008a00ec01f0d060124341801d00850106001807c803b1a0c018807b00d21a0c0234001800600740308029000a000400f801907ba000c00b8011003642ac286849d0c42004c2cd804f0d06011c1b1804100f5013e01c901100d5000600f80010006013c3418078809f007c00c8001007e00da00ec04d000a185c00e404d80060182020c59d1b4a450201ec577000900b6001800a804b000c00b4011811e004200ac0010c2a00b2004c683008500064428005007a064c2bd800107e602140b580090b1e155c00981951b6a3a440ef806502ba016a004c57b0b262a0c2c78ef51a960682000c6e30cfa493c15a803d002600042cd801f0032000c31385fb0fae00240ce8015004a01042f886830a1a01d2020c0652336016a012c04700b24a14008400987be0f4a000c003007a0b641ef81c50052185c01282cb00124924029819312f600047338d11063a08cc3568f0d18f500f61ef823c8077111402a40358ab606fa00ac1b5002900ce0c98276805f064c1c8402b8afa0142010c1ed00a900761ee90aa8033000c02e800d8d060122001c003003e00ec372827f0c36003477d8275005623b2006c021003e00640068055011a00bc19e86e5002600a400e80330b360294045829e805f218401d400d801a00ea00cc01d0042004c0c98019005e01ec2e780ce805f007401d8193003200d430d85790042004c37280290b362244313807b03fa1f1c2e1844500aa0036541800c80330084009824d00761b940148019005e061c10b4019849a203400c840d0e5a226438b80a5030e0ba2017c0050dca00a40108013150601540428137005e0d8c8af85cd00f500be01d803d235a00ba01dc003007500fe09b8084803b000c00e803b8076016401080130dca00a42cd8015000a016c032857700810076372827f003a001201dc0050006005401080130076189c31d807b0052127426c87d70f7a23bc03f403b8076155c02f403b803e196c30e802100261844014859b0cea000c00a8055010a064c03d88ef0b9a1ee479387d322260ad401f8ed7033a0f5c01d8082807f19a4286806f22be00d201dc59b009a1434027803f0076010c1b28486809f14342cd824d010201b48e6803c809b01bc0388035049a0202020c50d003e018c50c91cd0e7e250c37e87a7009a) (ReplayFast.packedGroup 3 0x42000c003001201d400680450036007c02e800100d60b6c042800f0052005c15a80390df21cd4394909f14d6004c11d858b24623b443228256802f0024001806b000200e43fd86f8801f01ac0338056801b000c004800d17a600a411f80130b3601ac00d850d0002007c02e8365010a121c01c400d8012000c00f82db00d6006c000805d0096002e03c83f88013002400580010052003c009801f0d0601240068030801f000c00b823f0036007c00080291bde00643418077006e00fc007400d8bc200ca004c00b001200a4000800d005e009a006c01f0019002e00f8019001600940008365000a008c013c6830061)) (q (ReplayFast.packedGroup 2 0x1e000801d110a000c008800d0026007c000801d0032002400180051506001c0c9857d0c460d8403d800f0d06000c025801f0016006a007c3650b3200dc00d850d03463f1c6fb86270f3e00d2006c00300c200260c98001001a0014541857d0006007c03d800704ce002401d8e98801b005471640098006) (ReplayFast.packedGroup 1 0x7000a15dc0018001085e49347af802a800700040018005000e10bc30f8a830afa01f406983590041001e0028003150601ec003803b0021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28369 : (runProg 6 (evenMask 217) (s28369,get4 s28369 0) p28369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h96 h104 h111 h112 h116 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u92 := (R (R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96) u124 124)
  have good : Claims4 f s28369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),(R Z5057 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5864 u115 115) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2748,(R Z7445 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z164,Z4276,Z164,Z164⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5238 u96 96) u107 107),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1837,Z6857,Z1837,Z1837⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7713 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4639,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,(R (R Z5437 u91 91) u96 96),Z1118,Z1118⟩,⟨(R Z2052 u48 48),Z6976,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3505⟩,⟨⟨Z557,(R (R Z4859 u76 76) u107 107),Z557,Z557⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5626 u96 96),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u126 Z2394 126),(R Z7178 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4012 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z780 u48 48),(R (R Z5088 u84 84) u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1741,Z6732,Z1741,Z1741⟩,⟨(R u126 Z2816 126),(R Z7523 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z984,(R Z5301 u124 124),Z984,Z984⟩,⟨Z1894,Z6885,Z1894,Z1894⟩,⟨Z3357,(R (R Z7757 u92 92) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R Z4736 u76 76) u91 91),Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5506 u91 91) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7038,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3547⟩,⟨⟨Z605,(R Z4918 u84 84),Z605,Z605⟩,⟨Z1401,(R Z5661 u124 124),Z1401,Z1401⟩,⟨Z2563,Z7232,Z2563,Z2563⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4111,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R (R Z5124 u84 84) u96 96),Z873,Z873⟩,⟨Z1765,Z6764,Z1765,Z1765⟩,⟨(R u127 Z2859 127),Z7582,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z294,(R (R Z4450 u96 96) u115 115),Z294,Z294⟩,⟨Z1044,(R Z5344 u96 96),Z1044,Z1044⟩,⟨Z1928,Z6901,Z1928,Z1928⟩,⟨Z3415,(R Z7818 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z462,(R (R Z4771 u76 76) u96 96),Z462,Z462⟩,⟨Z1187,(R Z5582 u124 124),Z1187,Z1187⟩,⟨Z2246,(R Z7085 u92 92),Z2246,Z2246⟩,Z3594⟩,⟨⟨Z650,(R (R Z4964 u91 91) u124 124),Z650,Z650⟩,⟨Z1464,(R Z5715 u124 124),Z1464,Z1464⟩,⟨Z2632,(R Z7273 u104 104),Z2632,Z2632⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z911 u84 84),(R (R Z5188 u84 84) u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1821,Z6818,Z1821,Z1821⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7616 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4505 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5388 u107 107) u124 124),Z1088,Z1088⟩,⟨Z1977,(R Z6936 u92 92),Z1977,Z1977⟩,Z3449⟩,⟨⟨Z515,(R (R Z4826 u76 76) u96 96),Z515,Z515⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5604 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7145,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3649⟩,⟨⟨Z689,(R Z5010 u124 124),Z689,Z689⟩,⟨(R u126 Z1544 126),(R Z5786 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2679,Z7337,Z2679,Z2679⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R (R Z5064 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z7469 u104 104),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z4300,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z972,(R Z5243 u96 96),Z972,Z972⟩,⟨Z1844,(R Z6861 u116 116),Z1844,Z1844⟩,⟨Z3319,(R (R Z7739 u92 92) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4686 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1124,(R (R (R Z5441 u91 91) u96 96) u124 124),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z6994 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3517⟩,⟨⟨Z561,(R (R Z4866 u76 76) u124 124),Z561,Z561⟩,⟨Z1349,(R (R Z5630 u96 96) u124 124),Z1349,Z1349⟩,⟨(R (R Z2425 u48 48) u63 63),Z7193,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u76 76) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z799 112),(R (R Z5099 u84 84) u91 91),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1750,Z6740,Z1750,Z1750⟩,⟨Z2826,(R Z7530 u92 92),Z2826,Z2826⟩⟩,⟨⟨Z265,(R Z4415 u124 124),Z265,Z265⟩,⟨Z988,(R (R Z5314 u91 91) u96 96),Z988,Z988⟩,⟨Z1903,Z6889,Z1903,Z1903⟩,⟨Z3375,(R (R Z7767 u92 92) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5515 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7055,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3564⟩,⟨⟨Z621,Z4933,Z621,Z621⟩,⟨Z1405,(R Z5677 u107 107),Z1405,Z1405⟩,⟨(R Z2584 u58 58),(R Z7249 u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4131 u84 84) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z879,(R Z5135 u84 84),Z879,Z879⟩,⟨Z1782,Z6789,Z1782,Z1782⟩,⟨(R Z2874 u115 115),(R Z7590 u92 92),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z298,(R Z4456 u96 96),Z298,Z298⟩,⟨Z1056,(R Z5349 u96 96),Z1056,Z1056⟩,⟨(R (R Z1949 u46 46) u54 54),Z6911,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3425,(R (R Z7825 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z484,(R (R Z4784 u76 76) u91 91),Z484,Z484⟩,⟨Z1197,(R (R Z5589 u96 96) u107 107),Z1197,Z1197⟩,⟨Z2256,(R Z7108 u92 92),Z2256,Z2256⟩,Z3613⟩,⟨⟨Z654,(R Z4981 u96 96),Z654,Z654⟩,⟨Z1475,(R (R Z5745 u115 115) u124 124),Z1475,Z1475⟩,⟨Z2667,(R Z7288 u116 116),Z2667,Z2667⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R Z5203 u115 115),Z915,Z915⟩,⟨Z1825,Z6831,Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z7651 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4531,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5406 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6947,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3455⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4830 u76 76) u96 96),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u57 Z1248 57),(R Z5609 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7153 u104 104),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3663⟩,⟨⟨Z693,Z5018,Z693,Z693⟩,⟨Z1553,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1553,Z1553⟩,⟨Z2683,(R (R Z7357 u92 92) u104 104),Z2683,Z2683⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),(R (R Z5073 u84 84) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z6719,Z1723,Z1723⟩,⟨(R u126 Z2800 126),Z7493,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4308 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z976,(R Z5256 u124 124),Z976,Z976⟩,⟨Z1859,(R Z6867 u116 116),Z1859,Z1859⟩,⟨Z3328,(R (R Z7746 u92 92) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4704 u115 115) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1128,(R Z5469 u91 91),Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R (R Z6999 u92 92) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3527⟩,⟨⟨Z565,(R (R (R Z4874 u76 76) u107 107) u124 124),Z565,Z565⟩,⟨(R Z1365 u59 59),(R (R Z5641 u96 96) u124 124),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7200 u116 116),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4052 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z5115 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z6745 u111 111),Z1756,Z1756⟩,⟨Z2838,(R Z7543 u111 111),Z2838,Z2838⟩⟩,⟨⟨Z270,(R Z4424 u96 96),Z270,Z270⟩,⟨Z994,(R Z5327 u96 96),Z994,Z994⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,⟨Z3382,(R Z7782 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z4751 u76 76) u84 84),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5519 u96 96) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z7062,Z2194,Z2194⟩,Z3570⟩,⟨⟨Z629,Z4942,Z629,Z629⟩,⟨Z1409,(R Z5693 u115 115),Z1409,Z1409⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z7253 u92 92),(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4147 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R (R Z5163 u84 84) u107 107) u124 124),Z887,Z887⟩,⟨Z1791,Z6795,Z1791,Z1791⟩,⟨(R u64 Z2887 64),(R (R Z7594 u92 92) u111 111),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4462 u96 96) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,Z5360,Z1072,Z1072⟩,⟨Z1960,Z6919,Z1960,Z1960⟩,⟨Z3433,(R (R Z7834 u104 104) u111 111),Z3433,Z3433⟩⟩,⟨⟨(R Z488 u76 76),(R Z4793 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1207,(R Z5594 u96 96),Z1207,Z1207⟩,⟨(R Z2264 u48 48),(R Z7129 u92 92),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3633⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4986 u96 96) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5758 u107 107),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2671,Z7298,Z2671,Z2671⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4240,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R (R Z5209 u91 91) u96 96),Z932,Z932⟩,⟨Z1829,(R Z6839 u92 92),Z1829,Z1829⟩,⟨(R (R Z3095 u58 58) u59 59),(R Z7691 u92 92),(R (R Z3095 u58 58) u59 59),(R (R Z3095 u58 58) u59 59)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4546 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,(R Z5415 u124 124),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z6953,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3470⟩,⟨⟨Z549,(R (R Z4835 u76 76) u96 96),Z549,Z549⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5614 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z7158 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3672⟩,⟨⟨Z701,Z5033,Z701,Z701⟩,⟨(R u127 Z1594 127),(R Z5826 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2689,Z7370,Z2689,Z2689⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3996 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R Z5079 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z6725,Z1734,Z1734⟩,⟨(R u126 Z2809 126),Z7506,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4362 u91 91) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,Z5273,Z980,Z980⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6878 u111 111),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3351,(R (R Z7752 u92 92) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5486 u91 91) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z7017 u104 104),Z2145,Z2145⟩,Z3533⟩,⟨⟨Z571,(R (R Z4899 u76 76) u124 124),Z571,Z571⟩,⟨Z1397,(R Z5647 u96 96),Z1397,Z1397⟩,⟨(R u57 Z2509 57),Z7218,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z5119 u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6755,Z1761,Z1761⟩,⟨(R Z2851 u63 63),(R Z7562 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z288,(R Z4440 u96 96),Z288,Z288⟩,⟨Z1030,(R Z5340 u96 96),Z1030,Z1030⟩,⟨Z1922,Z6897,Z1922,Z1922⟩,⟨Z3388,(R Z7808 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z453,(R (R Z4756 u76 76) u84 84),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5557 u107 107) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2214 u59 59),(R Z7072 u92 92),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3579⟩,⟨⟨Z644,(R Z4950 u124 124),Z644,Z644⟩,⟨Z1413,(R (R Z5700 u115 115) u124 124),Z1413,Z1413⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7263 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4179 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5180 u84 84),Z907,Z907⟩,⟨(R (R Z1817 u107 107) u115 115),Z6807,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2908,Z7599,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z315 7),Z4484,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5376,Z1076,Z1076⟩,⟨(R Z1972 u104 104),Z6925,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3441⟩,⟨⟨(R Z492 u76 76),(R (R Z4801 u76 76) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5599 u96 96) u107 107),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7133 u92 92),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3642⟩,⟨⟨Z680,Z4992,Z680,Z680⟩,⟨(R (R Z1499 u89 89) u125 125),Z5775,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2675,Z7314,Z2675,Z2675⟩,Z3806⟩⟩,⟨⟨⟨Z156,(R Z4263 u96 96),Z156,Z156⟩,⟨Z942,(R Z5233 u124 124),Z942,Z942⟩,⟨Z1833,(R Z6844 u92 92),Z1833,Z1833⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7698,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4611 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,(R (R Z5432 u91 91) u96 96),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z6962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3495⟩,⟨⟨Z553,(R Z4841 u76 76),Z553,Z553⟩,⟨Z1331,(R (R (R Z5620 u96 96) u107 107) u115 115),Z1331,Z1331⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7167 u111 111),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3679⟩,⟨⟨Z705,(R Z5047 u115 115),Z705,Z705⟩,⟨(R u64 Z1616 64),(R Z5854 u115 115),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7405,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R (R Z5058 u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5866 u115 115) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2755,(R Z7449 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z165,Z4284,Z165,Z165⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5239 u96 96),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1838,(R Z6858 u104 104),Z1838,Z1838⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7716 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4643 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,(R (R (R Z5438 u91 91) u96 96) u115 115),Z1119,Z1119⟩,⟨Z2053,(R Z6982 u92 92),Z2053,Z2053⟩,Z3506⟩,⟨⟨Z558,(R Z4862 u76 76),Z558,Z558⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5627 u96 96) u115 115),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2412,Z7179,Z2412,Z2412⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4018 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z783 u48 48),(R (R (R Z5089 u84 84) u91 91) u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1743,Z6733,Z1743,Z1743⟩,⟨(R u126 Z2818 126),(R Z7524 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4408,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z985,(R (R Z5305 u115 115) u124 124),Z985,Z985⟩,⟨Z1895,Z6886,Z1895,Z1895⟩,⟨Z3359,(R (R (R Z7761 u92 92) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4738 u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5509 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7043 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3550⟩,⟨⟨Z609,(R (R Z4919 u84 84) u124 124),Z609,Z609⟩,⟨Z1402,(R Z5663 u107 107),Z1402,Z1402⟩,⟨Z2576,(R Z7238 u92 92),Z2576,Z2576⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4115 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,(R (R (R Z5125 u84 84) u96 96) u124 124),Z875,Z875⟩,⟨Z1768,(R Z6769 u92 92),Z1768,Z1768⟩,⟨(R u127 Z2860 127),(R Z7586 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z295,(R (R Z4451 u96 96) u115 115),Z295,Z295⟩,⟨Z1046,(R Z5346 u96 96),Z1046,Z1046⟩,⟨Z1931,(R Z6907 u92 92),Z1931,Z1931⟩,⟨Z3420,(R Z7820 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z472,(R Z4774 u76 76),Z472,Z472⟩,⟨Z1193,(R Z5584 u124 124),Z1193,Z1193⟩,⟨Z2250,Z7087,Z2250,Z2250⟩,Z3595⟩,⟨⟨Z651,(R Z4977 u124 124),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5723 u107 107) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u59 59),(R Z7276 u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z912 u84 84),(R (R Z5190 u84 84) u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1822,Z6822,Z1822,Z1822⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7636,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4506 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5391,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6939,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3451⟩,⟨⟨Z519,(R (R Z4827 u76 76) u96 96),Z519,Z519⟩,⟨(R u57 Z1239 57),(R Z5605 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7146,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z690,Z5015,Z690,Z690⟩,⟨(R u126 Z1545 126),(R Z5793 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2680,Z7346,Z2680,Z2680⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z723 7),(R Z5067 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2769 u125 125),(R Z7472 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z4303,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,(R Z5244 u96 96),Z973,Z973⟩,⟨Z1846,(R Z6864 u104 104),Z1846,Z1846⟩,⟨Z3322,(R Z7741 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R Z4687 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1125,(R Z5451 u91 91),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z6995 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519⟩,⟨⟨Z562,(R (R Z4870 u76 76) u107 107),Z562,Z562⟩,⟨Z1358,(R (R Z5638 u96 96) u115 115),Z1358,Z1358⟩,⟨(R (R Z2426 u48 48) u63 63),Z7194,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4036 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5100 u84 84) u91 91) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1752,Z6741,Z1752,Z1752⟩,⟨Z2828,Z7533,Z2828,Z2828⟩⟩,⟨⟨Z267,(R Z4416 u124 124),Z267,Z267⟩,⟨Z989,(R (R Z5318 u91 91) u107 107),Z989,Z989⟩,⟨Z1905,Z6890,Z1905,Z1905⟩,⟨Z3376,(R (R Z7768 u92 92) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5516 u96 96) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7056,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3566⟩,⟨⟨Z625,(R Z4935 u124 124),Z625,Z625⟩,⟨Z1406,(R (R Z5678 u107 107) u124 124),Z1406,Z1406⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7250 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4137 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R (R Z5136 u84 84) u124 124),Z881,Z881⟩,⟨Z1787,(R Z6791 u116 116),Z1787,Z1787⟩,⟨Z2878,(R Z7591 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R Z4459 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,(R (R Z5350 u96 96) u124 124),Z1058,Z1058⟩,⟨Z1956,(R Z6912 u104 104),Z1956,Z1956⟩,⟨Z3427,(R Z7827 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z485,(R (R Z4786 u76 76) u96 96),Z485,Z485⟩,⟨Z1200,(R Z5590 u96 96),Z1200,Z1200⟩,⟨Z2257,Z7112,Z2257,Z2257⟩,Z3615⟩,⟨⟨Z657,(R (R Z4982 u96 96) u107 107),Z657,Z657⟩,⟨Z1476,(R Z5748 u124 124),Z1476,Z1476⟩,⟨Z2668,Z7294,Z2668,Z2668⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u84 84),Z5204,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1826,Z6832,Z1826,Z1826⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z7668 u104 104),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4539,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5408 u115 115),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z6949 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4832 u76 76) u96 96),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u57 Z1250 57),(R Z5611 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7154,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3665⟩,⟨⟨Z695,(R Z5019 u124 124),Z695,Z695⟩,⟨Z1554,(R (R Z5812 u107 107) u124 124),Z1554,Z1554⟩,⟨Z2684,(R Z7358 u92 92),Z2684,Z2684⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3980 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),(R Z5074 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,⟨(R u126 Z2803 126),Z7495,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z194,(R (R Z4318 u91 91) u96 96),Z194,Z194⟩,⟨Z977,(R Z5263 u115 115),Z977,Z977⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6869 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3337,(R Z7748 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),Z4711,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5471 u91 91) u124 124),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z7000 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3528⟩,⟨⟨Z566,(R (R Z4881 u76 76) u124 124),Z566,Z566⟩,⟨(R Z1366 u59 59),(R (R Z5643 u96 96) u115 115),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R Z7205 u92 92),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z5116 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z6746 u116 116),Z1758,Z1758⟩,⟨Z2848,(R Z7544 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z271,(R Z4427 u96 96),Z271,Z271⟩,⟨Z995,(R Z5331 u107 107),Z995,Z995⟩,⟨Z1919,Z6894,Z1919,Z1919⟩,⟨Z3384,(R Z7798 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z441,(R (R Z4752 u76 76) u84 84),Z441,Z441⟩,⟨(R u71 Z1169 71),(R Z5530 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z7064,Z2196,Z2196⟩,Z3572⟩,⟨⟨Z631,Z4946,Z631,Z631⟩,⟨Z1410,Z5695,Z1410,Z1410⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R Z7254 u92 92) u111 111),(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,(R Z5166 u84 84),Z895,Z895⟩,⟨(R Z1813 u107 107),(R Z6796 u92 92),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2888,(R (R Z7595 u92 92) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4463 u96 96) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R Z5361 u124 124),Z1073,Z1073⟩,⟨Z1968,Z6920,Z1968,Z1968⟩,⟨Z3434,(R (R Z7844 u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z489 u76 76),(R Z4796 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1212,(R Z5595 u96 96),Z1212,Z1212⟩,⟨(R Z2267 u48 48),(R Z7130 u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3635⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4987 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5759 u107 107) u124 124),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2672,Z7300,Z2672,Z2672⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z5213 u91 91) u107 107),Z935,Z935⟩,⟨Z1830,(R Z6840 u92 92),Z1830,Z1830⟩,⟨(R u126 Z3207 126),(R (R Z7692 u92 92) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4575,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R Z5418 u91 91) u96 96),Z1107,Z1107⟩,⟨(R u7 Z1996 7),Z6958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3471⟩,⟨⟨Z550,(R (R (R Z4836 u76 76) u96 96) u124 124),Z550,Z550⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5615 u96 96) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z7159,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3674⟩,⟨⟨Z702,(R Z5034 u124 124),Z702,Z702⟩,⟨(R u127 Z1595 127),(R (R Z5830 u115 115) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2691,Z7377,Z2691,Z2691⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4000 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z5080 u84 84),Z758,Z758⟩,⟨Z1735,(R Z6726 u104 104),Z1735,Z1735⟩,⟨(R u126 Z2812 126),(R Z7512 u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z981,(R Z5275 u124 124),Z981,Z981⟩,⟨Z1871,(R Z6879 u116 116),Z1871,Z1871⟩,⟨Z3352,(R Z7753 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),(R Z4722 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5497 u91 91) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z7020 u116 116),Z2151,Z2151⟩,Z3534⟩,⟨⟨Z572,(R (R Z4901 u76 76) u124 124),Z572,Z572⟩,⟨Z1398,(R (R Z5648 u96 96) u124 124),Z1398,Z1398⟩,⟨(R u57 Z2512 57),Z7220,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5121 u84 84) u96 96),Z864,Z864⟩,⟨Z1762,Z6757,Z1762,Z1762⟩,⟨(R u127 Z2853 127),(R Z7568 u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z289,(R Z4445 u96 96),Z289,Z289⟩,⟨Z1032,(R Z5341 u96 96),Z1032,Z1032⟩,⟨Z1923,(R Z6898 u111 111),Z1923,Z1923⟩,⟨Z3390,(R (R Z7809 u104 104) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z456,(R (R (R Z4759 u76 76) u84 84) u107 107),Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z5564 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z7075,Z2242,Z2242⟩,Z3589⟩,⟨⟨Z646,(R (R Z4953 u91 91) u96 96),Z646,Z646⟩,⟨Z1414,(R Z5703 u124 124),Z1414,Z1414⟩,⟨Z2619,Z7266,Z2619,Z2619⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4182 u84 84) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z5181 u84 84) u124 124),Z908,Z908⟩,⟨Z1818,(R Z6808 u92 92),Z1818,Z1818⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7603 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4499,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5378,Z1077,Z1077⟩,⟨(R Z1974 u104 104),Z6926,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3443⟩,⟨⟨Z499,(R (R (R Z4811 u76 76) u91 91) u124 124),Z499,Z499⟩,⟨(R Z1231 u84 84),(R Z5600 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2295,(R (R Z7134 u92 92) u111 111),Z2295,Z2295⟩,Z3644⟩,⟨⟨Z681,(R Z4993 u107 107),Z681,Z681⟩,⟨(R u126 Z1533 126),(R Z5777 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2676,(R Z7322 u92 92),Z2676,Z2676⟩,Z3808⟩⟩,⟨⟨⟨Z161,(R Z4264 u96 96),Z161,Z161⟩,⟨Z943,(R Z5235 u96 96),Z943,Z943⟩,⟨Z1834,(R (R Z6846 u92 92) u116 116),Z1834,Z1834⟩,⟨(R u127 (R u123 Z3255 123) 127),Z7705,(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4614 u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R (R Z5433 u91 91) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3498⟩,⟨⟨Z554,(R Z4846 u76 76),Z554,Z554⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z5621 u96 96) u107 107),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7168 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),(R (R Z5049 u115 115) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 Z1626 64),(R (R Z5855 u115 115) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7413 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R (R Z5060 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5869 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,(R (R Z7451 u92 92) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z166,Z4291,Z166,Z166⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5241 u96 96),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1839,Z6859,Z1839,Z1839⟩,⟨Z3317,(R Z7728 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z4679,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,(R (R Z5439 u91 91) u96 96),Z1121,Z1121⟩,⟨(R Z2054 u48 48),(R Z6990 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3509⟩,⟨⟨Z559,(R (R Z4863 u76 76) u115 115),Z559,Z559⟩,⟨Z1346,(R Z5628 u96 96),Z1346,Z1346⟩,⟨(R (R Z2422 u48 48) u63 63),Z7181,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4020 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z784 u48 48),(R (R Z5090 u84 84) u91 91),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1746,(R Z6738 u92 92),Z1746,Z1746⟩,⟨Z2821,(R (R Z7526 u92 92) u104 104),Z2821,Z2821⟩⟩,⟨⟨Z247,Z4411,Z247,Z247⟩,⟨Z986,(R Z5308 u124 124),Z986,Z986⟩,⟨Z1897,Z6887,Z1897,Z1897⟩,⟨Z3372,(R (R Z7764 u92 92) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4739 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5512 u96 96) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z7044,Z2177,Z2177⟩,Z3551⟩,⟨⟨Z618,(R Z4924 u96 96),Z618,Z618⟩,⟨Z1403,(R Z5670 u124 124),Z1403,Z1403⟩,⟨(R (R Z2581 u54 54) u58 58),Z7241,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4123 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z876,(R Z5132 u84 84),Z876,Z876⟩,⟨Z1773,Z6772,Z1773,Z1773⟩,⟨(R u127 Z2865 127),(R Z7588 u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z296,(R (R Z4452 u96 96) u115 115),Z296,Z296⟩,⟨Z1049,(R (R Z5347 u96 96) u115 115),Z1049,Z1049⟩,⟨Z1937,Z6909,Z1937,Z1937⟩,⟨Z3422,(R Z7823 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z476,(R (R Z4775 u76 76) u107 107),Z476,Z476⟩,⟨Z1194,(R Z5587 u96 96),Z1194,Z1194⟩,⟨Z2251,Z7089,Z2251,Z2251⟩,Z3596⟩,⟨⟨Z652,(R Z4979 u96 96),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5730 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u59 59),(R Z7278 u104 104),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R Z4203 u96 96),Z88,Z88⟩,⟨(R Z913 u84 84),(R Z5195 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,Z6823,Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R Z7646 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4507 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5395 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6940,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3452⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4828 u76 76) u96 96),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u57 Z1242 57),(R (R Z5606 u96 96) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2330,(R Z7147 u104 104),Z2330,Z2330⟩,Z3656⟩,⟨⟨Z691,(R Z5016 u115 115),Z691,Z691⟩,⟨(R u126 Z1546 126),(R (R Z5794 u107 107) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2681,(R Z7355 u92 92),Z2681,Z2681⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3895 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z725 7),(R Z5070 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,⟨(R (R Z2770 u113 113) u125 125),Z7490,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4306 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z974,(R (R Z5245 u96 96) u124 124),Z974,Z974⟩,⟨Z1848,Z6865,Z1848,Z1848⟩,⟨Z3326,(R Z7742 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R Z4688 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1126,(R (R Z5452 u91 91) u124 124),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R (R Z6996 u92 92) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521⟩,⟨⟨Z563,(R (R (R Z4871 u76 76) u107 107) u115 115),Z563,Z563⟩,⟨(R Z1363 u59 59),(R Z5639 u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u112 Z2493 112),Z7196,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R (R Z5102 u84 84) u96 96),Z811,Z811⟩,⟨Z1754,(R Z6743 u104 104),Z1754,Z1754⟩,⟨Z2832,Z7539,Z2832,Z2832⟩⟩,⟨⟨Z268,(R Z4421 u96 96),Z268,Z268⟩,⟨Z990,(R Z5321 u91 91),Z990,Z990⟩,⟨Z1909,(R Z6891 u92 92),Z1909,Z1909⟩,⟨Z3378,(R Z7777 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R Z4748 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5517 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7058 u92 92),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3568⟩,⟨⟨Z626,(R Z4939 u96 96),Z626,Z626⟩,⟨Z1407,Z5684,Z1407,Z1407⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7251 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4138 u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R (R Z5146 u84 84) u124 124),Z882,Z882⟩,⟨Z1788,Z6793,Z1788,Z1788⟩,⟨Z2884,(R (R Z7592 u92 92) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z303 7),(R Z4460 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1067,Z5353,Z1067,Z1067⟩,⟨Z1957,(R Z6915 u116 116),Z1957,Z1957⟩,⟨Z3428,(R Z7828 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z486,(R Z4787 u76 76),Z486,Z486⟩,⟨Z1203,(R Z5592 u96 96),Z1203,Z1203⟩,⟨Z2258,(R Z7118 u92 92),Z2258,Z2258⟩,Z3620⟩,⟨⟨Z663,(R Z4983 u96 96),Z663,Z663⟩,⟨Z1481,(R Z5750 u124 124),Z1481,Z1481⟩,⟨Z2669,Z7295,Z2669,Z2669⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z5205,Z924,Z924⟩,⟨Z1827,(R Z6834 u104 104),Z1827,Z1827⟩,⟨(R u64 Z3088 64),(R Z7676 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4540,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R (R Z5410 u115 115) u124 124),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z6951,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3458⟩,⟨⟨Z547,(R (R (R Z4833 u76 76) u96 96) u115 115),Z547,Z547⟩,⟨(R u57 Z1251 57),(R (R Z5612 u96 96) u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7155 u111 111),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3670⟩,⟨⟨Z699,(R Z5026 u107 107),Z699,Z699⟩,⟨Z1556,(R (R Z5814 u107 107) u124 124),Z1556,Z1556⟩,⟨Z2685,(R (R Z7359 u92 92) u111 111),Z2685,Z2685⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R (R Z5075 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z6721 u92 92),Z1726,Z1726⟩,⟨(R u126 Z2806 126),(R Z7499 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4319 u91 91) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z978,(R Z5266 u124 124),Z978,Z978⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6874 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3339,(R (R Z7749 u92 92) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),(R Z4714 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z7003,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3530⟩,⟨⟨Z569,(R (R Z4892 u76 76) u124 124),Z569,Z569⟩,⟨Z1395,(R (R Z5644 u96 96) u115 115),Z1395,Z1395⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z7207,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4071 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z5117 u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z6749,Z1759,Z1759⟩,⟨(R Z2849 u63 63),Z7545,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z272,(R Z4428 u96 96),Z272,Z272⟩,⟨Z1023,(R Z5335 u115 115),Z1023,Z1023⟩,⟨Z1920,Z6895,Z1920,Z1920⟩,⟨Z3385,(R Z7800 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z450,(R (R (R Z4753 u76 76) u84 84) u91 91),Z450,Z450⟩,⟨(R u71 Z1171 71),(R Z5540 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7069,Z2207,Z2207⟩,Z3574⟩,⟨⟨Z635,Z4948,Z635,Z635⟩,⟨Z1411,(R Z5696 u124 124),Z1411,Z1411⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R Z7255 u92 92) u116 116),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R (R Z5170 u84 84) u124 124),Z897,Z897⟩,⟨(R (R Z1815 u107 107) u115 115),Z6800,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2897,(R Z7596 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4464 u96 96) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5369,Z1074,Z1074⟩,⟨Z1969,(R Z6922 u92 92),Z1969,Z1969⟩,Z3437⟩,⟨⟨(R Z490 u76 76),(R (R Z4797 u76 76) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1224,(R (R Z5596 u96 96) u124 124),Z1224,Z1224⟩,⟨(R Z2268 u48 48),(R Z7131 u92 92),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3637⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4988 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z5765,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2673,Z7301,Z2673,Z2673⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4247 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z5220 u91 91) u124 124),Z938,Z938⟩,⟨Z1831,(R Z6841 u92 92),Z1831,Z1831⟩,⟨(R u126 Z3208 126),(R (R Z7695 u92 92) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4579,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,(R (R Z5429 u91 91) u124 124),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3472⟩,⟨⟨Z551,(R Z4839 u76 76),Z551,Z551⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5617 u96 96) u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z7163 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩,⟨⟨Z703,Z5043,Z703,Z703⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5833 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2719,(R Z7378 u104 104),Z2719,Z2719⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,(R Z5085 u84 84),Z770,Z770⟩,⟨Z1738,(R Z6729 u116 116),Z1738,Z1738⟩,⟨(R u126 Z2813 126),Z7516,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z5283 u107 107) u124 124),Z982,Z982⟩,⟨Z1879,(R (R Z6881 u111 111) u116 116),Z1879,Z1879⟩,⟨Z3353,(R (R Z7754 u92 92) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R Z4723 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7025 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3545⟩,⟨⟨Z599,(R (R Z4908 u84 84) u96 96),Z599,Z599⟩,⟨Z1399,(R (R Z5650 u96 96) u124 124),Z1399,Z1399⟩,⟨(R u57 Z2518 57),Z7223,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3732⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,⟨Z865,(R (R (R Z5122 u84 84) u96 96) u115 115),Z865,Z865⟩,⟨Z1763,Z6760,Z1763,Z1763⟩,⟨Z2854,Z7569,Z2854,Z2854⟩⟩,⟨⟨Z291,(R Z4447 u96 96),Z291,Z291⟩,⟨Z1038,(R Z5342 u96 96),Z1038,Z1038⟩,⟨Z1924,(R Z6899 u116 116),Z1924,Z1924⟩,⟨Z3412,(R (R Z7810 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z459,(R (R Z4765 u76 76) u84 84),Z459,Z459⟩,⟨Z1182,(R Z5575 u124 124),Z1182,Z1182⟩,⟨Z2244,Z7076,Z2244,Z2244⟩,Z3591⟩,⟨⟨Z647,(R Z4956 u91 91),Z647,Z647⟩,⟨Z1447,(R Z5705 u124 124),Z1447,Z1447⟩,⟨Z2620,(R Z7267 u104 104),Z2620,Z2620⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4183 u84 84) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5184 u84 84) u115 115),Z909,Z909⟩,⟨Z1819,Z6809,Z1819,Z1819⟩,⟨(R (R Z2926 u116 116) u128 128),Z7612,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4502,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5379,Z1079,Z1079⟩,⟨Z1975,Z6933,Z1975,Z1975⟩,Z3445⟩,⟨⟨Z503,(R (R Z4813 u76 76) u96 96),Z503,Z503⟩,⟨(R Z1232 u96 96),(R Z5602 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2310,(R (R Z7135 u92 92) u116 116),Z2310,Z2310⟩,Z3645⟩,⟨⟨Z682,(R Z5000 u124 124),Z682,Z682⟩,⟨(R u126 Z1535 126),(R (R Z5781 u115 115) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2677,Z7323,Z2677,Z2677⟩,Z3809⟩⟩,⟨⟨⟨Z162,Z4271,Z162,Z162⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5236 u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1835,Z6849,Z1835,Z1835⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7707 u104 104),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4615 u107 107) u124 124),Z334,Z334⟩,⟨Z1115,(R (R (R Z5434 u91 91) u96 96) u107 107),Z1115,Z1115⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6969 u116 116),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3501⟩,⟨⟨Z555,(R (R Z4847 u76 76) u124 124),Z555,Z555⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z5622 u96 96) u107 107),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u126 Z2391 126),(R (R Z7170 u111 111) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3690⟩,⟨⟨(R u7 Z710 7),(R Z5052 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1627 u30 30),(R Z5858 u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7428,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R Z5062 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2766 u113 113) u125 125),Z7464,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4299,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z971,(R (R Z5242 u96 96) u115 115),Z971,Z971⟩,⟨Z1842,(R Z6860 u111 111),Z1842,Z1842⟩,⟨Z3318,(R Z7734 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),Z4683,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1123,(R (R Z5440 u91 91) u96 96),Z1123,Z1123⟩,⟨(R Z2055 u48 48),(R Z6993 u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3512⟩,⟨⟨Z560,(R Z4865 u76 76),Z560,Z560⟩,⟨Z1347,(R Z5629 u96 96),Z1347,Z1347⟩,⟨(R Z2423 u48 48),(R Z7192 u92 92),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4028 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 Z788 112),(R (R Z5096 u84 84) u91 91),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1749,Z6739,Z1749,Z1749⟩,⟨Z2825,(R (R Z7529 u92 92) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z262,(R Z4414 u124 124),Z262,Z262⟩,⟨Z987,(R Z5310 u124 124),Z987,Z987⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨Z3373,(R (R (R Z7766 u92 92) u111 111) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R Z4740 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5513 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z7049,Z2180,Z2180⟩,Z3563⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨Z1404,(R Z5672 u107 107),Z1404,Z1404⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7248 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4127 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,(R (R Z5133 u84 84) u115 115),Z877,Z877⟩,⟨Z1779,(R Z6783 u92 92),Z1779,Z1779⟩,⟨(R u127 Z2866 127),(R Z7589 u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z297,(R Z4455 u96 96),Z297,Z297⟩,⟨Z1053,(R Z5348 u96 96),Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z6910,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3424,(R (R Z7824 u104 104) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z483,(R (R Z4782 u76 76) u124 124),Z483,Z483⟩,⟨Z1195,(R Z5588 u96 96),Z1195,Z1195⟩,⟨Z2252,(R Z7097 u92 92),Z2252,Z2252⟩,Z3609⟩,⟨⟨Z653,(R Z4980 u96 96),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5741 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2637 u59 59),Z7282,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4204 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u84 84),(R Z5199 u107 107),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1824,(R Z6829 u92 92),Z1824,Z1824⟩,⟨(R u57 Z2946 57),(R (R Z7650 u92 92) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4524,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5404,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6946,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3454⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4829 u76 76) u96 96) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5608 u96 96) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7148,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3661⟩,⟨⟨Z692,Z5017,Z692,Z692⟩,⟨(R Z1547 u96 96),(R (R Z5805 u107 107) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2682,(R Z7356 u92 92),Z2682,Z2682⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),(R (R Z5071 u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,Z6718,Z1718,Z1718⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7491 u92 92),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4307 u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z975,Z5255,Z975,Z975⟩,⟨Z1853,(R Z6866 u111 111),Z1853,Z1853⟩,⟨Z3327,(R (R Z7743 u92 92) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4703 u115 115) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1127,(R (R Z5462 u91 91) u124 124),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z6997 u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3524⟩,⟨⟨Z564,(R (R Z4873 u76 76) u107 107),Z564,Z564⟩,⟨(R Z1364 u59 59),(R Z5640 u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z7198,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4043 u76 76) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z5113 u84 84) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z6744,Z1755,Z1755⟩,⟨Z2837,(R Z7541 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z269,(R Z4423 u96 96),Z269,Z269⟩,⟨Z992,(R (R Z5325 u91 91) u124 124),Z992,Z992⟩,⟨Z1911,Z6892,Z1911,Z1911⟩,⟨Z3380,(R Z7780 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4749 u76 76) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1165 71),(R Z5518 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u122 122),Z7061,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3569⟩,⟨⟨Z628,Z4940,Z628,Z628⟩,⟨Z1408,(R Z5685 u124 124),Z1408,Z1408⟩,⟨Z2605,(R (R Z7252 u92 92) u104 104),Z2605,Z2605⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4139 u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R Z5155 u84 84) u124 124),Z883,Z883⟩,⟨Z1790,Z6794,Z1790,Z1790⟩,⟨Z2885,(R Z7593 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4461 u96 96) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,(R Z5354 u107 107),Z1070,Z1070⟩,⟨Z1959,Z6917,Z1959,Z1959⟩,⟨Z3430,(R (R Z7830 u111 111) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z487 u76 76),(R Z4788 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1205,(R (R Z5593 u96 96) u115 115),Z1205,Z1205⟩,⟨Z2262,(R Z7128 u92 92),Z2262,Z2262⟩,Z3632⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4985 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,(R (R Z5756 u107 107) u115 115),Z1487,Z1487⟩,⟨Z2670,(R Z7297 u92 92),Z2670,Z2670⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4239,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5206 u124 124),Z926,Z926⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,⟨(R u64 Z3089 64),(R Z7689 u92 92),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4543,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5413 u124 124),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6952,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3469⟩,⟨⟨Z548,(R (R Z4834 u76 76) u96 96),Z548,Z548⟩,⟨Z1288,(R Z5613 u96 96),Z1288,Z1288⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7156 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3671⟩,⟨⟨Z700,(R (R Z5027 u107 107) u124 124),Z700,Z700⟩,⟨Z1574,(R Z5823 u115 115),Z1574,Z1574⟩,⟨Z2686,(R (R Z7360 u92 92) u116 116),Z2686,Z2686⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3988 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z5076 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z6723,Z1729,Z1729⟩,⟨(R u126 Z2807 126),Z7504,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4359 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z979,(R Z5268 u107 107),Z979,Z979⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6876 u104 104) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3341,(R Z7750 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4715 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5482 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7004 u104 104),Z2136,Z2136⟩,Z3531⟩,⟨⟨Z570,(R (R (R Z4896 u76 76) u115 115) u124 124),Z570,Z570⟩,⟨Z1396,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1396,Z1396⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R Z7217 u92 92),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4072 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z6754 u92 92),Z1760,Z1760⟩,⟨(R Z2850 u63 63),(R Z7547 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z287,(R (R Z4436 u96 96) u107 107),Z287,Z287⟩,⟨Z1027,(R Z5338 u124 124),Z1027,Z1027⟩,⟨Z1921,(R Z6896 u104 104),Z1921,Z1921⟩,⟨Z3386,(R Z7801 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z452,(R (R (R Z4755 u76 76) u84 84) u96 96),Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5549 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u59 59),Z7070,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3575⟩,⟨⟨Z641,Z4949,Z641,Z641⟩,⟨Z1412,(R Z5699 u115 115),Z1412,Z1412⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7256 u92 92),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4170 u84 84) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,(R (R Z5178 u84 84) u115 115),Z899,Z899⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z6804 u116 116),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u64 Z2898 64),Z7598,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4472,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R Z5371 u124 124),Z1075,Z1075⟩,⟨(R Z1971 u104 104),Z6923,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3439⟩,⟨⟨Z491,(R (R (R Z4800 u76 76) u91 91) u96 96),Z491,Z491⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5598 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2279 112),(R (R Z7132 u92 92) u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3641⟩,⟨⟨Z679,(R (R Z4989 u96 96) u124 124),Z679,Z679⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5766 u124 124),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2674,Z7308,Z2674,Z2674⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R Z4248 u124 124),Z141,Z141⟩,⟨Z940,(R Z5222 u96 96),Z940,Z940⟩,⟨Z1832,(R (R Z6843 u92 92) u104 104),Z1832,Z1832⟩,⟨(R u126 Z3209 126),(R Z7696 u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4582 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R (R Z5431 u91 91) u96 96),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R Z6961 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3475⟩,⟨⟨Z552,(R (R Z4840 u76 76) u107 107),Z552,Z552⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5619 u96 96) u107 107),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z7165 u104 104) u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3677⟩,⟨⟨Z704,(R Z5045 u124 124),Z704,Z704⟩,⟨Z1614,(R Z5835 u124 124),Z1614,Z1614⟩,⟨Z2735,(R Z7381 u116 116),Z2735,Z2735⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R (R Z5086 u84 84) u124 124),Z779,Z779⟩,⟨Z1740,Z6731,Z1740,Z1740⟩,⟨(R u126 Z2815 126),(R Z7520 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z983,(R Z5290 u124 124),Z983,Z983⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,⟨Z3355,(R Z7755 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z386 u104 104),(R Z4735 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1143 7),(R (R Z5504 u91 91) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7032 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3546⟩,⟨⟨Z602,(R (R Z4916 u84 84) u115 115),Z602,Z602⟩,⟨Z1400,(R Z5658 u115 115),Z1400,Z1400⟩,⟨Z2560,(R Z7225 u116 116),Z2560,Z2560⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R (R Z5123 u84 84) u96 96),Z869,Z869⟩,⟨Z1764,(R Z6762 u116 116),Z1764,Z1764⟩,⟨Z2855,(R Z7578 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z293,(R Z4448 u96 96),Z293,Z293⟩,⟨Z1041,(R (R Z5343 u96 96) u107 107),Z1041,Z1041⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,⟨Z3413,(R Z7813 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z461,(R (R (R Z4766 u76 76) u84 84) u124 124),Z461,Z461⟩,⟨Z1183,(R (R Z5579 u115 115) u124 124),Z1183,Z1183⟩,⟨Z2245,Z7078,Z2245,Z2245⟩,Z3593⟩,⟨⟨Z649,(R Z4962 u91 91),Z649,Z649⟩,⟨Z1461,Z5713,Z1461,Z1461⟩,⟨Z2623,Z7268,Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u84 84) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R (R (R Z5185 u84 84) u115 115) u124 124),Z910,Z910⟩,⟨Z1820,(R Z6816 u116 116),Z1820,Z1820⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7613 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4503,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z5380 u124 124),Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z6934,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3446⟩,⟨⟨Z514,(R (R Z4824 u76 76) u124 124),Z514,Z514⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5603 u96 96) u115 115),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7136 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z683,Z5008,Z683,Z683⟩,⟨(R u126 Z1536 126),(R Z5784 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2678,Z7325,Z2678,Z2678⟩,Z3818⟩⟩,⟨⟨⟨Z163,Z4272,Z163,Z163⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5237 u96 96),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1836,Z6856,Z1836,Z1836⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7712,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4636,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,(R (R Z5435 u91 91) u96 96),Z1116,Z1116⟩,⟨Z2042,(R Z6972 u92 92),Z2042,Z2042⟩,Z3503⟩,⟨⟨Z556,(R (R Z4857 u76 76) u124 124),Z556,Z556⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u126 Z2393 126),Z7173,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3691⟩,⟨⟨(R u7 Z713 7),(R Z5054 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5860 u124 124),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7444 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28369 ok28369)
