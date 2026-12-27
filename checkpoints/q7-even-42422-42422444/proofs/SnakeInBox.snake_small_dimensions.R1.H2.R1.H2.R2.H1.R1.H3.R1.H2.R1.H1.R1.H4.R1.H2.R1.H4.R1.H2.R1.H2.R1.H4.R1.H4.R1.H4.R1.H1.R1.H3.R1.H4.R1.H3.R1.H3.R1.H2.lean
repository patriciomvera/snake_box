import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s42579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 1026938371845161046) (lf 15235080355) (lf 15235080355)) (node (lf 12953559197) (lf 918836586081779770) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 8560081958509419560968) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 352267) (lf 3227975) (lf 352267) (lf 352267)) (node (lf 89464347826477860678565896) (lf 7896071240443822080028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15235375299) (lf 8412697198885266473044) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 7231952416195958210572) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1116998268757737512) (lf 11745452199) (lf 11745452199)) (node (lf 129207314768067) (lf 1103464382010146836) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 6494019610548032061466) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897410068490) (lf 819754091852234763) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104703966975552176150) (lf 8486340042399976734772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107619411) (lf 1103509463866605616) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 7305739412282139934768) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 125351842578443) (lf 125906229502117) (lf 125906229502117)) (node (lf 11732417495893667069982) (lf 1116994970223247418) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909938767) (lf 7305577262904345001996) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 963856089681149980) (lf 129205167055019) (lf 129205167055019)) (node (lf 15369674949) (lf 1035945569556414550) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 738671705165398036) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 91882494649641645491159056) (lf 126451354222632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912724082829) (lf 1103489670912180246) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 747687704002871332) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 864791193073483830) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 9150539922645040398388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522401300) (lf 1103509465343000646) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 936849883469054008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 774704900767809564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12819292335) (lf 963875880890449984) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 7453178237092054122508) (lf 14967070879) (lf 14967070879))) (node (node (lf 1433745) (lf 3440987) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 963864884028997672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15503777987) (lf 1117018059967430756) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 8560117993903508357140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 1116978478555529244) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 1103486373316771876) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 882795692824231972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 990895282651824268) (lf 1116994971229945914) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 136902151184567) (lf 837769593765707830) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 5682263782215928414216) (lf 122609976631495) (lf 122609976631495)) (lf 3178765))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 7527082315773431414812) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304816) (lf 1116998268758130752) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789603) (lf 8560027917512914272268) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957257) (lf 3539301) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 963870381587218472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362498449544) (lf 1103490769484300296) (lf 114362498449544) (lf 114362498449544)) (node (lf 199018786078794) (lf 738675003700281370) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 10134659209) (lf 125351036780555) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 9150566939844758159404) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827023) (lf 134701315194918) (lf 1827023) (lf 1827023)) (node (lf 2023655) (lf 7674674288259443916838) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 1035940071326973963) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 9150548930943806783542) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 6125057697579801018376) (lf 1794139) (lf 1794139)) (lf 3326229)))) (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1117010364392734806) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 9150539925943575281722) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 999919527894007962) (lf 8560145008904202862600) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 42333143932933) (lf 3162443) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831894059) (lf 864776897878818844) (lf 58827831894059) (lf 58827831894059)) (node (lf 11953868503918561476612) (lf 9150611997831264501844) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307497435301) (lf 7453340366678639755276) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (node (lf 1433767) (lf 1026937269984591912) (lf 1433767) (lf 1433767)) (node (lf 1053962173263995074) (lf 1103478675661520916) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15772475567) (lf 747687700647411744) (lf 15772475567) (lf 15772475567))) (node (node (lf 102814874558611) (lf 954862086109429812) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 7822284277342989189172) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 134702523154488) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 8560118009296671146032) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 126452897808486) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691405471) (lf 918839884616663104) (lf 106115691405471) (lf 106115691405471)) (node (lf 1576312102153994270) (lf 8191020978444014092300) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 918828892453732493) (lf 3424597) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064430763) (lf 8486529180390187106332) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117111747289221) (lf 1117010363386036310) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 882786895388737556) (lf 15504007367) (lf 15504007367))) (node (node (lf 99516339626131) (lf 126452897726475) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995961004) (lf 136347495825448) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871693) (lf 134701180551200) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 8560054952304818077732) (lf 679987) (lf 679987))) (node (node (lf 1279039888305635340) (lf 963870384875814966) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 31339772813353) (lf 981883682330198068) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 134704133767248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 1044946171204403274) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 918820090991149084) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356228145) (lf 8634058116775067467840) (lf 35738356228145) (lf 35738356228145)) (node (lf 14899970256) (lf 747674506507845644) (lf 14899970256) (lf 14899970256))) (node (node (lf 1695879) (lf 3162463) (lf 1695879) (lf 1695879)) (node (lf 130304007577771) (lf 819754091852234792) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466157489704943750) (lf 1117021358502314090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 855766396733489174) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256777031044682629126) (lf 98965106622504) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 5302214727) (lf 1103496268921569316) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 1044925280483475492) (lf 2007221) (lf 2007221))) (node (node (lf 4228128799) (lf 954868679756480523) (lf 4228128799) (lf 4228128799)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 6493920521460625080328) (lf 122609976533143) (lf 122609976533143)) (lf 3293453))) (node (node (node (lf 1368199) (lf 3244351) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 9150395794262824747036) (lf 31339370061861) (lf 31339370061861)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7453232280287582666764) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940489) (lf 3457383) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 864793387331960872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127557309071496) (lf 1103503963624030216) (lf 127557309071496) (lf 127557309071496)) (node (lf 1630361895557480490) (lf 882790193923620890) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 101165137297544) (lf 136348502523944) (lf 101165137297544) (lf 101165137297544)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271052884099088) (lf 1103483075184492586) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 8560145025396877279270) (lf 16577781943) (lf 16577781943))) (node (node (lf 10625612834976808796176) (lf 1117004866834595916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816351084699) (lf 9150611981338590085174) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 738665111585325064) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 1053962166686400523) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244511) (lf 981886980865081402) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 666609712812425228) (lf 14832853149) (lf 14832853149))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 9150503880653881835548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295802051) (lf 9150639019429028773972) (lf 14295802051) (lf 14295802051)) (node (lf 9003074083391570215076) (lf 6125012668180596998164) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1026938369496236072) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388921869) (lf 134700107235348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892527) (lf 828753594659684384) (lf 1892527) (lf 1892527))) (node (node (lf 120409073868947) (lf 1026919677798285323) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 8486367063997741006900) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 1103509464806129726) (lf 14698569923) (lf 14698569923)) (node (lf 2023615) (lf 7453367412465659838520) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 1117019159478976523) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575607) (lf 8412670166292385923136) (lf 12953575607) (lf 12953575607)) (node (lf 14967070879) (lf 6051225687487578062860) (lf 14967070879) (lf 14967070879))) (node (node (lf 253963) (lf 3424599) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 9150621008329054142554) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6125057704176870785044) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147990677) (lf 810733698323546123) (lf 12147990677) (lf 12147990677)) (node (lf 105564995944592) (lf 7527082324569524437036) (lf 105564995944592) (lf 105564995944592)) (node (lf 121509793800333) (lf 134703462531104) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7453277329477995986980) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186389) (lf 1116992771199516683) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524279136297) (lf 9150611980239078457396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1103509466953613406) (lf 1761367) (lf 1761367)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 1116978477548240924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35737953509409) (lf 8634103152771341254720) (lf 35737953509409) (lf 35737953509409)) (node (lf 1802448) (lf 891789696731185164) (lf 1802448) (lf 1802448))) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739125901) (lf 963869282075574312) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077639) (lf 1103466580228128776) (lf 15638077639) (lf 15638077639)) (node (lf 13282196222757368004648) (lf 7674584207470803320854) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12282159251) (lf 105562176487464) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 918828889500385324) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 1103475378334548006) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 6789194543922755797030) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 1035933474257109003) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 864791191529979958) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951382) (lf 6493929528659879837704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244303))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57728185999397) (lf 7896026204447548293148) (lf 57728185999397) (lf 57728185999397)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 6494019602851450667020) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14026940553) (lf 3359083) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 918839882200645672) (lf 4228259887) (lf 4228259887)) (node (lf 50032947060803) (lf 1103473177566429196) (lf 50032947060803) (lf 50032947060803)) (node (lf 15772442795) (lf 84668301180954) (lf 15772442795) (lf 15772442795))) (node (node (lf 12349259912) (lf 918828887084204043) (lf 12349259912) (lf 12349259912)) (node (lf 9002857885867424645268) (lf 7084369478396991160372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712335) (lf 1103509463463952426) (lf 1712335) (lf 1712335)) (node (lf 8121032761) (lf 7453277332776530870314) (lf 8121032761) (lf 8121032761))) (node (node (lf 2885984291) (lf 1026937272333533268) (lf 2885984291) (lf 2885984291)) (node (lf 846779546229620890) (lf 9150639002936354357302) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 7010510420318724866056) (lf 122610379350219) (lf 122610379350219)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1117012562409111563) (lf 99517413499043) (lf 99517413499043)) (node (lf 96111964126363120197550110) (lf 1035930176393625658) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 6493920523659648335884) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3178833) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 954848890426392604) (lf 102815948431523) (lf 102815948431523)) (node (lf 125908377182403) (lf 9150566962934502342742) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238713586335782) (lf 7305604288900155785236) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416572945) (lf 1117012562409111592) (lf 35737416572945) (lf 35737416572945)) (node (lf 1495239061920104460) (lf 1103473178237517846) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 1044931877552914464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983818403986) (lf 98963563118603) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7010591510958326464662) (lf 918833287546896436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1103509465208782916) (lf 48933972254741) (lf 48933972254741)) (node (lf 991345) (lf 8560181064089500958776) (lf 991345) (lf 991345)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 1117021358502264843) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 6789095450437302304780) (lf 1827023) (lf 1827023))) (node (node (lf 647215) (lf 3277145) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 819749693805658152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12027736550504384708614) (lf 1035953266137808996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 6789149498030877360148) (lf 1908841) (lf 1908841))) (node (node (lf 14295670933) (lf 981870486713761803) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 1103473179177041956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 828752497295687716) (lf 2023603) (lf 2023603))) (node (node (lf 846763051944411276) (lf 981886979388424203) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 66524816023593) (lf 9150639001836842729524) (lf 66524816023593) (lf 66524816023593)) (node (lf 52232641470535) (lf 6124949611188743929864) (lf 52232641470535) (lf 52232641470535)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 8412490002516081475612) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 1035933474928508992) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 6125057699778824273932) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 1053941275965161512) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027366537) (lf 1103478674856214536) (lf 14027366537) (lf 14027366537)) (node (lf 16712016101) (lf 8560036930209727168534) (lf 16712016101) (lf 16712016101))) (node (node (lf 14429905047) (lf 116557292929064) (lf 14429905047) (lf 14429905047)) (node (lf 1387137825643986964) (lf 8412679162496524402732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 7010591501604692099110) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 105560632983563) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814563866) (lf 954863184077553718) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 189121973370964) (lf 738665108095631368) (lf 189121973370964) (lf 189121973370964)) (lf 3178773))) (node (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 57727649128457) (lf 8412553052910864777244) (lf 57727649128457) (lf 57727649128457)) (node (lf 13624729795) (lf 9150639015030982262860) (lf 13624729795) (lf 13624729795)) (node (lf 13134550210374361710628) (lf 6789194529629104635916) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1026926274868150312) (lf 11879702699) (lf 11879702699)) (node (lf 99740291179273090748661770) (lf 1103492968776024076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 7231871359099246788634) (lf 15906726093) (lf 15906726093))) (node (node (lf 32437539397651) (lf 1035922479140667403) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 9150404814656219037748) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712273) (lf 1103490772168654896) (lf 1712273) (lf 1712273)) (node (lf 136905708437736) (lf 7453340383171314171946) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013838499) (lf 116557293158484) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 8486367067296275890234) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 6789194527430081380360) (lf 122610245066955) (lf 122610245066955)) (lf 3375389))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1035945571099918422) (lf 12013887651) (lf 12013887651)) (node (lf 12685058221) (lf 9150503897146556252218) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 7010591485112017682440) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 614411) (lf 3260743) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 8338874188302428700867) (lf 981901274516242516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 7453313345080875483148) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 112157702848552) (lf 12819226795) (lf 12819226795)) (node (lf 981897982156300482) (lf 1103472078591655956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1067481769849749676) (lf 7453250302382673575962) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421711769747) (lf 864790093561856052) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 837768494254080052) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 1103489673193881656) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 7453313364872084783152) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1117018060974129252) (lf 125905692565637) (lf 125905692565637)) (node (lf 11732412989545260630046) (lf 7822338327135587500096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312102422495310) (lf 7453151215494289850380) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 774704907479523460) (lf 3342673) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167022243) (lf 9150548916650155622428) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295801989) (lf 9150621006130030886998) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 747678904554356756) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537312403) (lf 3416479) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 1117019159478976552) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793849541) (lf 134700241453078) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 8560036937906308562980) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 864791188308672523) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 8412679166894570913844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 1103496271471706186) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 8560226100085774745656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 810733698323644444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 9150548936441364922432) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 7674539165976971395084) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695889) (lf 3473755) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 1026915279751708712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430101703) (lf 1053968764158951526) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 7674755343157132083220) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957683957892) (lf 1116978477548142603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 837764096207568940) (lf 12148170899) (lf 12148170899)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7674737337554715590692) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 1116994970222805003) (lf 1302559) (lf 1302559)) (node (lf 16711622839) (lf 9150422830154240180278) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 666607513789169672) (lf 122609976631447) (lf 122609976631447)) (lf 3195149))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 8412526031313100505116) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272048) (lf 954875278705459276) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 6494001588452941152268) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 1026920777309929512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476048404616) (lf 1103492968507588616) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 199018786078762) (lf 747682203089240090) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 12416376981) (lf 126452897726504) (lf 12416376981) (lf 12416376981)) (node (lf 103916265447589) (lf 1026915280557473836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 1103503965637296166) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 828753596807315494) (lf 2023639) (lf 2023639))) (node (node (lf 14966841503) (lf 1053954470104891403) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276715) (lf 981884781841825846) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 6493992579054663139336) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)))) (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 1117010363385823243) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1044909887320686600) (lf 1810651) (lf 1810651))) (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 9150449837458353291292) (lf 58827831861283) (lf 58827831861283)) (node (lf 11953940561512599404548) (lf 1035944470044786772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229124) (lf 909804096448970764) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161207443) (lf 3473779) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 1035944469373550632) (lf 1564847) (lf 1564847)) (node (lf 1053962173398212802) (lf 1103489670777962516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925327) (lf 792723697592205344) (lf 1925327) (lf 1925327))) (node (node (lf 120407060603027) (lf 954862082686615563) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698602707) (lf 1103509464403476536) (lf 14698602707) (lf 14698602707)) (node (lf 1810621) (lf 8560145030894435418160) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 126451354222603) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575611) (lf 9150503900445091135552) (lf 12953575611) (lf 12953575611)) (node (lf 12913148743045081579550) (lf 8559955859918876213260) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918828892453707908) (lf 3473749) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944578930204834) (lf 1026906484464451612) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125907840311429) (lf 1026940569324912730) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 891794094777696276) (lf 15504007335) (lf 15504007335))) (node (node (lf 117108525670547) (lf 136348502523915) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409680) (lf 6715425585324827770924) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323589) (lf 134701314785312) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 6789194542823244169252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279038238836817932) (lf 981884780365135883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 1103509466014089296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 1044949469739286608) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 954848888546983964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356228129) (lf 981890279399964736) (lf 35738356228129) (lf 35738356228129)) (node (lf 1818844) (lf 828739301008474124) (lf 1818844) (lf 1818844))) (node (node (lf 1433759) (lf 3211615) (lf 1433759) (lf 1433759)) (node (lf 103915460059301) (lf 837768490630152232) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027382981) (lf 1103458883646619656) (lf 14027382981) (lf 14027382981)) (node (lf 66527500738601) (lf 6125057705276382412822) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777044238822162438) (lf 98959536488459) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 8486367059599694495788) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 134701180977188) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 6789167522324991524902) (lf 2023543) (lf 2023543))) (node (node (lf 6375612447) (lf 981890277923356683) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780468) (lf 8412580088802280210486) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116066455) (lf 8559955857719852957704) (lf 135804116066455) (lf 135804116066455)) (lf 3326221))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 6863008536317934354460) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7674593209172499939340) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456909) (lf 3539303) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 963872580610506792) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1103509461182251016) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 891797393312579610) (lf 15906726091) (lf 15906726091))) (node (node (lf 10067542152) (lf 136347495235595) (lf 10067542152) (lf 10067542152)) (node (lf 9002857885867424759956) (lf 9150638997438796218412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513271052884082704) (lf 1103486373719425066) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16577650871) (lf 8560181054193896308774) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297071879269629968) (lf 1117004865827602443) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 855787295844221098) (lf 1035927977370370102) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 8560027915313891016712) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 119855828041818) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356211759) (lf 9150566947541339553850) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810645) (lf 6051198665889813790732) (lf 1810645) (lf 1810645))) (node (node (lf 81000834017453136398098442) (lf 3457357) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 7896161312436369653788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369543875) (lf 1117009263874408532) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041038983332) (lf 6789095454835348815892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 117655261069352) (lf 35737416605737) (lf 35737416605737)) (node (lf 42336231399437) (lf 1103509461987557396) (lf 42336231399437) (lf 42336231399437)) (node (lf 128658297176238) (lf 936839987327189024) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 837756402579759250) (lf 1035926877187244043) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 100617327796375) (lf 8633941016587685855284) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 1103490773510832196) (lf 14698569875) (lf 14698569875)) (node (lf 16577716415) (lf 7674728341350577111096) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 872488965) (lf 3440941) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 128651921064042) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8486457142587358347328) (lf 12953575599) (lf 12953575599)) (node (lf 14967038159) (lf 6125012663782550487052) (lf 14967038159) (lf 14967038159))) (node (node (lf 385035) (lf 3178841) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1053928082228723740) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687883331) (lf 1053962167089184858) (lf 56630687883331) (lf 56630687883331)) (node (lf 15503777959) (lf 6493992585651732906004) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295474325) (lf 819740897712504843) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 134703730999328) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7674638258362913259556) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 864793392096739386) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953542185) (lf 1035926877858742324) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232775721031) (lf 5460866824533992112136) (lf 52232775721031) (lf 52232775721031)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 6641602571436743295004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543137) (lf 1026926275673751616) (lf 4362543137) (lf 4362543137)) (node (lf 1859683) (lf 909804095509102604) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 981883680853491752) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027382921) (lf 134699301470216) (lf 14027382921) (lf 14027382921)) (node (lf 136904835916005) (lf 8560027923010472411158) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642899) (lf 105557411561483) (lf 14429642899) (lf 14429642899)) (node (lf 1387139475112869924) (lf 9150503889449974857772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14966989007) (lf 1103478676869480486) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112407) (lf 1053947873035026443) (lf 4228112407) (lf 4228112407)) (node (lf 32439015923739) (lf 9150449851752004452406) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108003719927611542) (lf 8559964864919107715080) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260687))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 819740901605031964) (lf 57727112224777) (lf 57727112224777)) (node (lf 13624713411) (lf 1035940071998275660) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 7453250294686092181516) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 58829040083011) (lf 1103475376589717516) (lf 58829040083011) (lf 58829040083011)) (node (lf 15772246187) (lf 8560027925209495666714) (lf 15772246187) (lf 15772246187))) (node (node (lf 12349243528) (lf 954857688062918700) (lf 12349243528) (lf 12349243528)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 1712333) (lf 1103483075587145776) (lf 1712333) (lf 1712333)) (node (lf 8120901689) (lf 792726998811541546) (lf 8120901689) (lf 8120901689))) (node (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 855786745484361882) (lf 1116992771199991862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 7305658325498614562824) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 1035953265466703883) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732417495893935570990) (lf 9150620990736868098106) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832803997) (lf 6789068428839538032652) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3211601) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295867589) (lf 8634103164865969160278) (lf 14295867589) (lf 14295867589)) (node (lf 108203214755541699262988326) (lf 7453178241490100633620) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190509573) (lf 3473785) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446953) (lf 1035953265466703912) (lf 62126769446953) (lf 62126769446953)) (node (lf 1495237412451287052) (lf 1103475377260806166) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7583965233) (lf 6494001601647080685604) (lf 7583965233) (lf 7583965233))) (node (node (lf 981886983952621714) (lf 1116991671687872519) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651925158) (lf 9150503893848021368884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257522516036) (lf 1103496271203270726) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991297) (lf 7674755362948341383224) (lf 991297) (lf 991297)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 136347495825415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325111) (lf 8043744292016778559552) (lf 12819325111) (lf 12819325111)) (node (lf 1826975) (lf 7010456379322219577356) (lf 1826975) (lf 1826975))) (node (node (lf 81605370723245044590002182) (lf 3342681) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 864785690750451752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12027736550504854511622) (lf 9150621013826612281444) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 8560036929110215540756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 1035913683047514123) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405347) (lf 7084369473998944649260) (lf 3691405347) (lf 3691405347)) (node (lf 8707854109071898132620) (lf 1103475378200330276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 8560118002699601379364) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 1035930175722176523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719541) (lf 1116991671688364084) (lf 106115288719541) (lf 106115288719541)) (node (lf 65427317907527) (lf 6493884492663606050824) (lf 65427317907527) (lf 65427317907527)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 774704905331245084) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 9150620994035402981440) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 6493992581253686394892) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 98963563118632) (lf 103915460010125) (lf 103915460010125)) (node (lf 15637979273) (lf 1103483072902791176) (lf 15637979273) (lf 15637979273)) (node (lf 136355080093924) (lf 7453250300183650320406) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 100615985488019) (lf 116553870016523) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387139475112755220) (lf 963864885774172204) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1695947) (lf 1103490771497566246) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 7231952430489609371686) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095707) (lf 1116998269764829248) (lf 12819095707) (lf 12819095707)) (node (lf 1414162721943142426) (lf 9150539923744552026166) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549304248486510676) (lf 747672307484590088) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3195157))) (node (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 57728185999369) (lf 837755300114546716) (lf 57728185999369) (lf 57728185999369)) (node (lf 14161600707) (lf 1117004865827897420) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 7453277316283856453644) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1812111379) (lf 3539307) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1035933474257109032) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385788735498) (lf 1103496267310956556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 7305658335394219212826) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738724379) (lf 1053936877918584843) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 7084387492795500675124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 1103492971191943216) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 8560199070791429079082) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15235063971) (lf 116555749425163) (lf 15235063971) (lf 15235063971)) (node (lf 12685107357) (lf 8633941019886220738618) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 7305703361494888349704) (lf 122610245066907) (lf 122610245066907)) (lf 3440925))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1035945568885194763) (lf 15235113123) (lf 15235113123)) (node (lf 12685058205) (lf 8412670162993851039802) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 828737104132898824) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 8486367050803601473564) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 7674674273965792755724) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 1433771) (lf 1117004865827602472) (lf 1433771) (lf 1433771)) (node (lf 1053955576194228418) (lf 1103473178103300116) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925351) (lf 7305739400187512029210) (lf 1925351) (lf 1925351))) (node (node (lf 102815008792731) (lf 864790088797028363) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957911) (lf 9150422829054728552500) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 1103490772705525816) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 7674674293757002055728) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 1117018059967332363) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405495) (lf 7896125303430559924288) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913148743045081579550) (lf 7674512144379207122956) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918820095555379332) (lf 3375445) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 837765199746654370) (lf 981870488190664732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15369543813) (lf 1053959968065929302) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 828743699054985236) (lf 15638257831) (lf 15638257831))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 128650377510952) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 1103509462121775126) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7453250307880231714852) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 954863185621057590) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 134703731114058) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1044936275599753272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 819740897712603164) (lf 100617059360931) (lf 100617059360931)) (node (lf 7084410014100092207262) (lf 8412697187890150195264) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967038111) (lf 693631314334793740) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302663) (lf 3490139) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 94565516541992) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503843527) (lf 9150639029324633423974) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 693636808134836246) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 94567060045864) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 1103490771363348516) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 891802892078989348) (lf 2007269) (lf 2007269))) (node (node (lf 2214846491) (lf 918839882200645643) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 7822284278442500816950) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 6051198663690790535176) (lf 118211661586583) (lf 118211661586583)) (lf 3244301))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 57728185999399) (lf 8486313007608072929308) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115490054320) (lf 9150539935839179931724) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007363) (lf 6789149493632830849036) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 100063074762792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127556637982856) (lf 1103496267042521096) (lf 127556637982856) (lf 127556637982856)) (node (lf 199018785882154) (lf 828746997589868570) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 12416376969) (lf 126450682626059) (lf 12416376969) (lf 12416376969)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513254010252525584) (lf 1103509463195516966) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023607) (lf 8191183122324250886182) (lf 2023607) (lf 2023607))) (node (node (lf 10625612834976808796176) (lf 112159246647372) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105015911276699) (lf 9150566945342316298294) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 6789140484234552836104) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)))) (node (node (node (node (lf 155659) (lf 3195173) (lf 155659) (lf 155659)) (node (lf 24741763391493) (lf 1026940568519524363) (lf 24741763391493) (lf 24741763391493)) (node (lf 35738356244535) (lf 963872582355566650) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 5534689831825006821388) (lf 14832853205) (lf 14832853205))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11953940565910645915652) (lf 9150621005030519259220) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229092) (lf 1044912086343942156) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013756563) (lf 3506547) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 116555749425192) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 1925295) (lf 1044925280483049504) (lf 1925295) (lf 1925295))) (node (node (lf 120409073885339) (lf 963869285364187188) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 8043645206227906461748) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134467) (lf 1103490773108179006) (lf 14430134467) (lf 14430134467)) (node (lf 134156258083004) (lf 1044931877553242160) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 1117019159478976519) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691372719) (lf 7896161332227578953792) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070935) (lf 5682272791614206427148) (lf 14967070935) (lf 14967070935))) (node (node (lf 385041) (lf 3490133) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 9150611967044938924060) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 125908377182341) (lf 9150612001129799385178) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 936830091722489876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283283) (lf 85764591550475) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 6862999537914772619308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 134701583253536) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 7231916400593078714404) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305586188) (lf 100064618741814) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953558569) (lf 8486529193584326639668) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 134705073340504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1026906483658653724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 14899970256) (lf 855760899175350284) (lf 14899970256) (lf 14899970256))) (node (node (lf 1695903) (lf 3244383) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 864790088797028392) (lf 95119232770189) (lf 95119232770189)) (node (lf 15637995717) (lf 1103463281693196296) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642281) (lf 6493992586751244533782) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044239291965446) (lf 100064618266664) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 864785693971841068) (lf 12550824083) (lf 12550824083)) (node (lf 6375989319) (lf 1103503965503078436) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 7453250308979743342630) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 1026926277217255488) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 8486367065097252634678) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 6051207670890045292552) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 7084369465202851627036) (lf 57727649128485) (lf 57727649128485)) (node (lf 5033746499) (lf 8486529206778466173004) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 747674509863337996) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940557) (lf 3228009) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 102262098051112) (lf 3288719403) (lf 3288719403)) (node (lf 50033081294923) (lf 1103463281961631756) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 909811792090497050) (lf 15906726059) (lf 15906726059))) (node (node (lf 12349259924) (lf 810742494416699403) (lf 12349259924) (lf 12349259924)) (node (lf 9002839869819446395028) (lf 1116987273641852972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448525) (lf 134701583630378) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 8560289140584953397286) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 963886874261880843) (lf 1335331) (lf 1335331)) (node (lf 855787295844221082) (lf 9150620988537844842550) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 6494001586253917896712) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 119854284357643) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 1026922977138868282) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810637) (lf 6124985642184786214924) (lf 1810637) (lf 1810637))) (node (node (lf 95118293082253) (lf 3490125) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 8043735265026314502172) (lf 102816082665643) (lf 102816082665643)) (node (lf 117111747289283) (lf 8412697199984778100822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3408249) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 1117010363385823272) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388872717) (lf 134700240994326) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 1044926379994693664) (lf 7584161873) (lf 7584161873))) (node (node (lf 981871590655615122) (lf 1053941275965161483) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 864790092018352180) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 1103496271069052996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1827007) (lf 8560172056890246201400) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 128650377510923) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953575583) (lf 8634031095177303195712) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 6272586616372495335436) (lf 1827031) (lf 1827031))) (node (node (lf 385055) (lf 3211609) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 9150638988642703196188) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664488512300269574) (lf 9150639022727563657306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805189808295) (lf 8560027921910960783380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147925125) (lf 837755296490422283) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 16442392608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 792723700276658212) (lf 2023651) (lf 2023651))) (node (node (lf 103914386186381) (lf 864793387331960843) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023605) (lf 9150620987438333214772) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775720983) (lf 5682227753418909384712) (lf 52232775720983) (lf 52232775720983)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 7527046286976412385308) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362477601) (lf 9150611986836148224064) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 936825693675978764) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3514795) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 1026919677798285352) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637995657) (lf 1103472077786349576) (lf 15637995657) (lf 15637995657)) (node (lf 15638257893) (lf 6494001593950499291158) (lf 15638257893) (lf 15638257893))) (node (node (lf 12282224791) (lf 112159246352424) (lf 12282224791) (lf 12282224791)) (node (lf 1387139475112869908) (lf 954857686519414828) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1712335) (lf 1103483074916057126) (lf 1712335) (lf 1712335)) (node (lf 7986798647) (lf 792724799788285990) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596055) (lf 105560632983559) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 918834387058524214) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553853078) (lf 693629111553441800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293455))) (node (node (node (lf 1188972292462395396) (lf 3195205) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339370061833) (lf 9150404801462079504412) (lf 31339370061833) (lf 31339370061833)) (node (lf 14161584323) (lf 9150621000632472748108) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 765688908372852748) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 936845489248239752) (lf 3441003) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228243499) (lf 963875879145439272) (lf 4228243499) (lf 4228243499)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 6494001596149522546714) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269787) (lf 981879282806915083) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 8412535051706494795828) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432081) (lf 1103486374122078256) (lf 14027432081) (lf 14027432081)) (node (lf 66527500640313) (lf 8560081977201117233194) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 1035944469373550603) (lf 11208532131) (lf 11208532131)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 121510733439179) (lf 747672310840082440) (lf 121510733439179) (lf 121510733439179)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1053967664244621323) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732417495893935570974) (lf 1053944574903140410) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832738461) (lf 7010429357724455305228) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3244369) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 8043744272225569259548) (lf 129205167038635) (lf 129205167038635)) (node (lf 15369609413) (lf 1026938370301657174) (lf 15369609413) (lf 15369609413)) (node (lf 15638257891) (lf 7674539170375017906196) (lf 15638257891) (lf 15638257891))) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 125351842578472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1495239061920055308) (lf 1103478675795738646) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792259289136) (lf 6789149506826970382372) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1286173) (lf 1116991672695062580) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 7896161325630509187124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531272257522515988) (lf 134703462678598) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925761) (lf 909828285704781880) (lf 925761) (lf 925761)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 136348502524016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 8412679173491640680512) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 7231817308207136849932) (lf 14967070935) (lf 14967070935))) (node (node (lf 1187975) (lf 3359067) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 918828887084204072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 98531217821735768159698950) (lf 1053967664647323748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 8560081965106489327636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 85770967580700) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 8412535047308448284716) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1103478676735262756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 8560145024297365651492) (lf 1859763) (lf 1859763))) (node (node (lf 990895282651873428) (lf 102263641997370) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639157) (lf 7084387493895012302902) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (lf 3293449))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 31339370061863) (lf 9150359765465805717532) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118384) (lf 1053947873438023744) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 7453223273088327909388) (lf 15772459235) (lf 15772459235))) (node (node (lf 2214731785) (lf 3457381) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 1116991671687872552) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077577) (lf 1103486371437723656) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 8560081966206000955414) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 117656804573224) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740197) (lf 9150548925446248644652) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966972615) (lf 1103492970520854566) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 7305739406784581795878) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579355) (lf 1116998268757737483) (lf 14966579355) (lf 14966579355)) (node (lf 11584834533905444192282) (lf 8486466144289054965814) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 189124053770326) (lf 792708304429383688) (lf 189124053770326) (lf 189124053770326)) (lf 3227925))) (node (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 89464347826477860678582308) (lf 9150422815860589019164) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15235342531) (lf 963886876006727764) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 792710506137124876) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1053947873035026472) (lf 12819243183) (lf 12819243183)) (node (lf 129206375243971) (lf 134699570364428) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676941) (lf 747682206444732442) (lf 15906676941) (lf 15906676941))) (node (node (lf 85231410240267290920763402) (lf 94565516541963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161703) (lf 7527109350565335220276) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 1103496269726875696) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 1044928579018358826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 12953559221) (lf 864793390553235514) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 7453277314084833198088) (lf 122610245001371) (lf 122610245001371)) (lf 3473693))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 117656804786262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12684992669) (lf 954865383100809274) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 8560117987306438590472) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 42333143965709) (lf 3342663) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831877675) (lf 8633941003393546321948) (lf 58827831877675) (lf 58827831877675)) (node (lf 55531042086981) (lf 1026937270790029396) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 8560117989505461846028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 963886874261880872) (lf 12819226791) (lf 12819226791)) (node (lf 1053962173398221003) (lf 1103475377126588436) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772475599) (lf 8560117997202043240474) (lf 15772475599) (lf 15772475599))) (node (node (lf 120407194837147) (lf 918833285130780683) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 7527136372163099492404) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 1103492971728814136) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 828759094365454384) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 1053968763756265483) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691405487) (lf 8412634137495366893632) (lf 106115691405487) (lf 106115691405487)) (node (lf 1576312102422429726) (lf 666609716570521612) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053937981860438178) (lf 9150566931048665137180) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 125908377247941) (lf 9150639020528540401750) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288199) (lf 855765297221861396) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14295408787) (lf 9060024331) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 1117021358502264872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793849485) (lf 1103509462390210586) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 765702102512386084) (lf 811059) (lf 811059))) (node (node (lf 1279039888305635348) (lf 954863182198259723) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35737953558581) (lf 9150548929844295155764) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1103509465611436106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3285391) (lf 8560289150480558047288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 864776894657396764) (lf 127005875298467) (lf 127005875298467)) (node (lf 1581121) (lf 8486484164185122619456) (lf 1581121) (lf 1581121)) (node (lf 14967087313) (lf 738667307118886924) (lf 14967087313) (lf 14967087313))) (node (node (lf 1433735) (lf 3539291) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503909063) (lf 1117019159479058534) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 7010456384819777716246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10256632915856606773254) (lf 94560953106443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 7896071249239915102252) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 1103492970386636836) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 936838888352776228) (lf 2007253) (lf 2007253))) (node (node (lf 2214846487) (lf 954868683179196480) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 7896071254737473241142) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 6124985639985762959368) (lf 135804653068487) (lf 135804653068487)) (lf 3260685))) (node (node (node (lf 1237127) (lf 3162431) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 810733702350274588) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 963882477960216652) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7305658327697637818380) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 1116992771199516712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127557309087880) (lf 134699301928968) (lf 127557309087880) (lf 127557309087880)) (node (lf 1630361895557480490) (lf 855768595756744730) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12416360585) (lf 9060614184) (lf 12416360585) (lf 12416360585)) (node (lf 101716973625493) (lf 1035922479812231212) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226540220432) (lf 1103478677137915946) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836638056464) (lf 112157702848523) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911211163) (lf 1026920778115612726) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 7305649318299359805448) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3227941) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 1035947767908483083) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356244527) (lf 9150548933142830039098) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853197) (lf 5682263784414951669772) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000833945388945089052676) (lf 3375437) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 918820093407363100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940565911115702276) (lf 1053958868554301524) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003056068993060733092) (lf 6051225691885624573972) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 1117009263874179112) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388921925) (lf 1103496267847827476) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892559) (lf 792724797103849504) (lf 1892559) (lf 1892559))) (node (node (lf 102815008776339) (lf 981883680853491723) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802102669463) (lf 8412580087702768582708) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 134702925807678) (lf 14430134419) (lf 14430134419)) (node (lf 2023647) (lf 8560145035292481929272) (lf 2023647) (lf 2023647)))) (node (node (node (lf 873787397950718084) (lf 3375405) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 1117019160485757030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691372703) (lf 8043735284817523802176) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827035) (lf 693631310576697356) (lf 1827035) (lf 1827035))) (node (node (lf 647185) (lf 3539285) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 1035913683719208988) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1035947768579670106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 81369766297620) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312389) (lf 774704900767711243) (lf 10537312389) (lf 10537312389)) (node (lf 105564995960976) (lf 7084360466799689891884) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323533) (lf 134701985955872) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7305703376888051138596) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 1116992772206690358) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524816023607) (lf 1026919678603984948) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653250196) (lf 134705744511064) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 85769423487004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592289) (lf 8486529200181396406336) (lf 4362592289) (lf 4362592289)) (node (lf 1818832) (lf 882782497342226444) (lf 1818832) (lf 1818832))) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 918833285130780712) (lf 130303739125925) (lf 130303739125925)) (node (lf 13356277897) (lf 1103464381204840456) (lf 13356277897) (lf 13356277897)) (node (lf 13282160193960349040680) (lf 7231862349700968775702) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84023517546408279781031942) (lf 100059182333963) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 9150449846254446313516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448523) (lf 1103509463061299236) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 8560054953404329705510) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 8633941017687197483062) (lf 34638576115755) (lf 34638576115755)) (node (lf 999917328870719638) (lf 6124994647185017716744) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211535))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 7822239228152575868956) (lf 31338833158153) (lf 31338833158153)) (node (lf 6644359235) (lf 1026932872743518284) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 8560036924712169029644) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 3342697) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1116994970222805032) (lf 3288719399) (lf 3288719399)) (node (lf 58829174317131) (lf 1103472078054785036) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772442827) (lf 936833390257373210) (lf 15772442827) (lf 15772442827))) (node (node (lf 101165137297544) (lf 864785690750451723) (lf 101165137297544) (lf 101165137297544)) (node (lf 9002857884217955877012) (lf 6863008549512073887796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448525) (lf 1103503965905731626) (lf 14027448525) (lf 14027448525)) (node (lf 8121032793) (lf 6789194546121779052586) (lf 8121032793) (lf 8121032793))) (node (node (lf 2617548835) (lf 981901273039798283) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 1053942375879884854) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765570287405265141786) (lf 6789149491433807593480) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1117012563415990362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 9150611983537613340730) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810589) (lf 6272559594774731063308) (lf 1810589) (lf 1810589))) (node (node (lf 112710479126669) (lf 3539277) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 8412670146501176623132) (lf 129204361732267) (lf 129204361732267)) (node (lf 125907840311491) (lf 981902374027870294) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 7231817312605183361044) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46731190509587) (lf 3424633) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 119854284357672) (lf 62126769446957) (lf 62126769446957)) (node (lf 1495239061920104516) (lf 1103472078725873686) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584161841) (lf 909823886718533664) (lf 7584161841) (lf 7584161841))) (node (node (lf 981886983952629915) (lf 98965107114036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135801968320663) (lf 9150449850652492824628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 134703328460868) (lf 1744981) (lf 1744981)) (node (lf 16510599358) (lf 7453376419664914595896) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 1117021359509012586) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015911309487) (lf 954868681635692608) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967038111) (lf 6493947545257412608012) (lf 14967038111) (lf 14967038111))) (node (node (lf 647199) (lf 3227993) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1116978477548830748) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736546106338197510) (lf 1117012562409291866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 6494001592850987663380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295408773) (lf 864776894657298443) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 810742498443296812) (lf 3959857203) (lf 3959857203)) (node (lf 8117504253868195217548) (lf 134705744511008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 8560081973902582349860) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 954865381221548043) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279119913) (lf 1053941276368257076) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106488855) (lf 630578716770140168) (lf 48934106488855) (lf 48934106488855)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 7822194192156302082076) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691421873) (lf 8634112159970596012096) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 76971719786508) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 3375461) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 1035926877187244072) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077637) (lf 1103473177297993736) (lf 15638077637) (lf 15638077637)) (node (lf 16712016103) (lf 6789149499130388987926) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429708439) (lf 112155286634507) (lf 14429708439) (lf 14429708439)) (node (lf 11363446580124630417428) (lf 9150539918246993887276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 13893198023) (lf 1103486373450989606) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 8560081975002093977638) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858207) (lf 105562176880704) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 9150503894947532996662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 7453178234893030866952) (lf 66526426882133) (lf 66526426882133)) (lf 3326223))) (node (node (node (lf 1188972292932182022) (lf 3227973) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57728186064937) (lf 7084387479601361141788) (lf 57728186064937) (lf 57728186064937)) (node (lf 15235326147) (lf 1053954470507790412) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 8560054939110678544396) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 981890277923356712) (lf 4228243495) (lf 4228243495)) (node (lf 99739700883462732043010058) (lf 1103490769752735756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 6789149501329412243482) (lf 15906726117) (lf 15906726117))) (node (node (lf 32437673631771) (lf 1026915279751708683) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 819754095744565300) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 1103489672657010736) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543862660726840) (lf 8560118005998136262698) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476967587) (lf 1053958868151468043) (lf 11476967587) (lf 11476967587)) (node (lf 12685107381) (lf 8412580091001303466042) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 8560036922513145774088) (lf 121510733373595) (lf 121510733373595)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 125353386180708) (lf 99517413499013) (lf 99517413499013)) (node (lf 11732417495893935505438) (lf 9150639005135377612858) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3260753) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082649251) (lf 8412679153700431380508) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758931077) (lf 9150611998930776129622) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 693635712381304852) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494582086001678942224) (lf 1117018059967332392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724082885) (lf 1103486372377247766) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 7305658340891777351716) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 1116991671687872523) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 954862084565925940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1103503967784779846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 8560199078488010473528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 136347495825419) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325087) (lf 8486466149786613104704) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 7305604284502109274124) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302673) (lf 3391835) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 954857684640038952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893165251) (lf 9150639028225121796196) (lf 13893165251) (lf 13893165251)) (node (lf 57731273498665) (lf 7453313349478921994260) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 85769423388683) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 819749697698054188) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 1103483074781839396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 7305793448880598712356) (lf 1728691) (lf 1728691))) (node (node (lf 990895282651873420) (lf 102262098051083) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526455) (lf 7822257256844736544822) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 8559919828922833928200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326217))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 7084360458003596869660) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304824) (lf 9150639008433912496192) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 738667310608580620) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473609) (lf 3506533) (lf 3288473609) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 864791188308672552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557309087940) (lf 1103489669972656136) (lf 127557309087940) (lf 127557309087940)) (node (lf 58830516477995) (lf 8560117995003019984918) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7896026205551422750854) (lf 125353386082344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995749) (lf 981879284283686956) (lf 103915996995749) (lf 103915996995749)) (node (lf 1695943) (lf 1103496269055787046) (lf 1695943) (lf 1695943)) (node (lf 16712130743) (lf 7453313359374526644262) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095703) (lf 1026932871938015243) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 963870383332311094) (lf 105016045559979) (lf 105016045559979)) (node (lf 189124053770324) (lf 1044909887320227848) (lf 189124053770324) (lf 189124053770324)) (lf 3277077))) (node (node (node (lf 221195) (lf 3211591) (lf 221195) (lf 221195)) (node (lf 89464347826477860678582280) (lf 7527136358968959959068) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14161633475) (lf 9150548947436481200212) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 8560081960708442816524) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 105560632983592) (lf 1450159) (lf 1450159)) (node (lf 129207314784459) (lf 1103509461450686476) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676909) (lf 8560036932408750424090) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590831888008332066826) (lf 1116987273641295883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123407855654) (lf 8043618184630142189620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 134701986283568) (lf 6107603027) (lf 6107603027)) (node (lf 136905574121656) (lf 7231952435987167510576) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 792708307113869320) (lf 120410684874907) (lf 120410684874907)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p42579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ba88ec79d03d5446e2b09100a23307d41154829898e174a3e9c829052502ee3e980baa22f03cc2a880d0a22b03cc889c55301a11f7e47e87dea22311340f2510f90fa1ed23d4c05d01061ea487a510d8fde21fa885c90711c9431686281eaa2130174884407780ba01da884c7b500ed424684880baa20f0bcc832510581e61f32881c87f1117248444547cd85f20342039c05d01761f3448f87b500e6001c833509580ba440a440c0bb212a05223e8c0bb0f9a1f4448f89110f6a2204881c071001212d2880c06905f6034287fc077215a07aa87ec447084143ee1bd9074a1f3030c19750f7806602423d2c0df0a921e9287ac54300ba11b425b50f380ba12da3ebc7d7017543c602e8148a1df05541ce50ed8f7222723d2c27900ba1e92875c7cd0175419e833823c920f248c483872aa1d3017412c803700dd439e1e88418a1cb1ee441f50e3a0ba01da870c0dd04be0bbc83a50df80ba00e403850dd889a0c8283ac05d213a234440d823b0026001c83a509d80ba1ef43f4909ca1234244120486b91fa21aa83cc0bb20f207aa86dc7e50fe1420600c80bb21021e8a416c8d1105921de4888876a1b307dc172488790de221a86bc8d10fe9435682390b6a1a7013c16690d183ee089a3e7c7cf0175420e1e880bb210605f27f0c0bb0ad23f843e650cfa15a07923f9c1f50fe5433602e80d5011a01c4865c7b90f89051e07e8146851b0f44146490180d22402864c0810519431e411891a9093248c424485d92462172862c7e5100d430e451886f0f951f2641688d10f91430607582d5064d428607582d5214142fe17d824aa17b2134411c9031045240617d8900917f248c45f49179232245a3eac7d50175229e49188a6a1770cdc1aa50b9866e0f5a85bc33706a51f6e3ed89210f6d42d62aa80d08f5703a43d550b382f642a2858c367044d42a619b90a8905302ec8408828904f247c41350af9222205a856c8070f7324443dc50ab80be02ec84a814ea1530d4c81d83d690b7249442d483d905220f418f484990920d4a3e1c9210f85417e82f831ea14f19dc835c72b20d6235a850c04f0145424e4908828a123424c40b481380c242823d5c04501451ea644380bb0f561f5a3d0c81310361e843d487b5110a4242852c7d101751e9605d87cd0fa21e843d287b5110242468488072a147244444050a183e608f284fc46d0b7a12f23d3c05f0f4d42760378005028d426e046831d0f8620f6490883ca133017c0a350978a9e03423d3c7a701751f9648887e4a12b1f94849c9110fa11e9e3d387d290871ea44215091801212da3f1c91f0fc5423e02f803701ba4236037905d817641743da47f3860e01a41c3824a8fcf23f43f947a78f4e1f9c0a35071a0e2204a845c1cd028d4226183839ea10f247c40947ef92421fba43ec91f10f9421605d90838fde420649087cea0ff200c0f3507d80c20974228823b03ca204c48f8802a0f702ec83cd05d100541de3f388fd103141d60a3806f20e71f8c838c91f0f6941be402906d92421f6a835c925120941a63d4881a91e7248c4795067903602ec3d487d484630c0c15442298452007c118506583e608ea831c1070335418618e905f817620ec82ec91f0f99416e02680a2a0b301a4183890183ea092a3d7c7af1201415e010802d044d4156077832aa0a71dac1df8159068e0e7242cc747093618642d347b18f62216281dd03b10b541460ff82010e81413e2009022a09b1d0c36b8778a09705641cf504982f6069a823c915208b248c42450438e920cf41b5504183f600ba81fc31b16c5214e4928852a07b1d1c2c1861b026616a281dc925108d40e62bf859c9213242439548a9923222a245ec8bd124a1fe23d9c7b3117a179a81bc5e907ae40d646288d510c522c645287ad924a22f22dfc5bf09ea22c42f387ad118140ce30b81bea06317a4817c72b11822464484502d87da0fbc1a582a68cdb19b43a0502b8ff6212e48c884aa05316042f4466d805200ac33650238c3a408a813c205204b0c141535023812e06fa810c4010f19407e18182a4a03b0c04153501b8c321bf42538534a0331be430784ff0a69405e3a2868b0f0e169a80ac57d0b35404e0fc81f707e140461f683f103ee403e18182a6a01b07dc16582a4a01710ac1f645d588f21752804c55708f2142a636cc6d200f401c35d86c718e9401e63d86bd18e531b66388c6f0d8231b2802c813123e20ea801c3f907e1400648f88669fff0ffc3c64ffd91061a9e47e87e68d3f1a7c35387409ff70fdc19f83689ff3032401741fb83f207ec3a04ff78ab2142a7fac06b0ef21d6c3ae84c89fe715840684ff1820a16527f7c6150a753fb639a873b0ba13fae3ad877c9193247c4644fe98c2a14fa3bfc7430efd3f9e3a187590ef53f962b28fe390fa3f8648f88989fbf049410c802e8bab155c28145cf8baa1cdc2e74fdd8c8e1e327edc4730a3e3f662a785029faf089410e802e9fab1c043988fd38c3a101c3c64fd18c3a1e327e7c30505513f360fe82a49f9713d437248d9924623627e4c6150f193f1e39f873703b2076c1ce4fc589ea17b27e1c6b31f653f060828fbf821e06f27dec5710af203427ddc10f03293ee639d87370d6e0c241254fb78b0e16240174fb584422b6a7d9c1fd0602094a7d8c5810bcd3ebe1d783b915c93eb611b83ad04f9) (q (ReplayFast.packedGroup 6 0x47ac4fa520390b61fe24ddc07f0102102c1ec842b1375480614e83eaa3ff224c46151fd87ea0ff48fdc9bb132647e619b83daa3ef07dc15351f5810602048f651f38f260fb28f8c75923df1e6451851ed8cae1b9a8f5c57f0bd922160308885214641a4852800f047947a600e8226a3cf1e243c58534a3cb183c303510ba2161a628f1c051014947861e88422a3bf0d9c029822ca3bb09e48edc46d23b312dc8ebd10f00dd475602f85bd123e3ff40a751d3834a02328e8c7490e8a08b28e7c03901be09e403751cd81b2144c01f8090a397185c0e051c9807212dc8e3d10f00e1471617e84592321470e3058615032a007405251c1808a02928dfc2ff237b155438951bb8c7218bc0688023032946e62c58600a36f07640838192a36b17ec7dd5169811a45a40f351b3821a0cfc0c951b1889a072486751af8b16182c3168600a35b08a4202822904560d041b551ab81b600fc28a8090a2cb1bdc8b251a98326065c0878600a34f1ed403751a5806e01ba895c66b2255468e0158103020a468626486a98d521abc3a0519f8c361e3223ec47d08f61d02841c08105ea420a3e9c08105ea0f443e9519da0e208f28cdc8cf0c5114be16c852ea33323b446085e6a32f15fc2f35133a2661fc248cc033123146560f790e920e208ea8c9c33d06d14646079832ea31f1574264518d8a8e22228c5c06703be03428c4c7630c6a1e5a8c3c071230b432c04751838df21bd283fc7e320fd460632e868aa2ff0bfc195517d81aa45ee0198070a2f317840c05177806e01c28bac42901a145ce17e81e322293fce0f18ff2a2e311a425a516f8df60b9a8b6c0ff02bd44b60ef8067225945ae0f3808f22d31f0c4025167847a005c25b4ff386163fca8b2c65d0de9458e8768564a2c301dc8afd0ad03cd1f2601980d50f91457619b83d4a2b7145404751598d4613228abc14920ee090a8aac1fb0455454e3a1878ca2a316f40a7514f911241fa8a6c8650e55452e3398216a293166408f5147a026089a86dc14921b605fa8a2c471099143ae85790eaa28707cc843882704760a4c1b983cd0889450630c878ca27f1e8c423513d88d212da89dc551099114be29780a685c7157c06842df85c61e2416f483d85da20f414751399132159289bc1e5226b201c899c7b900e144be1e684470889448e3dc8076a22f03b429680a6a1ff1bec17247c9811a1f2414750f78d4e43ce3dd807088ef11dc23a87408a67013c16e8533014d43c616e912ea1d707442a390a4a1c3074444450dd80de41cc89850cd86161112858c853108d20ae06f82ed006e0ac40f8828f213e20aa848c0d9007a0adc848509f8f7201ba1d0d0690f7a01da1ccc3990e720e8283ec0e320f9426e02e90fea12301f484d506780c2419a847c06121211e9604187a48f5315243d447a180c61e827fac1c7211d3f7e09a8fde851b0204146492581c21592491c5470ad1248617890dc923f152c84f491980fa4332488c7431fe9243e0359116921b071c8784909838e4382481c54521e523f603e90f691ef014c858406f80ba01ba03ac05d00e901c602e80708477018411d409180fa0242147c081051d05fe03f817e830301fc0c044b980c612e225bc063096d023603e808c89f3020c27c44b580c612d225ec063097912ee03184ba847f018411f424380c2090a11ec061047909060308240829f017c0a7414980be05220a5c05f0295053602f814c89ef020c27b408f80fa023a049c07d01250a4e040829289f7020c27d429181020a42478c743224523b648c890891cf246447348579232215a410c9191041236e48c88da9063248c41848d5922223b245bc911116d203e488880e8fbb24443ee4889923e43aa3cfc91f0f3d21c648f888890cb21c4432485190e2214241cc871107120964388824900321c440048c591aa2312456c8d51159225646a88948fff23543ff48ef920623da474c90311d1224e481889291bb240c46e47a3924a1e8a471c92511e1234e49288e290df21bc47748d190de234a45dc86f1175228e43788a290f721bc43d481191a22042467c8fd119d22e647e88b8901323f440440199242006243ac92110e92036490880c8e57243c395490b921a1caa482c90b0e551e8e482872a80331e8c00c479f8f3e0062867c0dd00ba433a20cc3d1039e0bd420c510780c2441a898c0fd2117017c845417d838a05f285fc069217d41363ad904c9fd71d0c7f5468d8e8a1a321b6c74906d90dbe3a4836e9f8701a47e1424b80d2092a129c06904a5093e034824e849b01a4126425180d209423bcc7430ef116a63a385a882bf019c0af468b8e8a1a2a349c7450d251a3e3a2868e8d231d1434845af8e8e16ba2d5c7470b55169e3a385a68b5b1d1c2d6436b8e920daa1b8c74906e10da63a483688efb1d0c3be477b8e861dea7fdc7491ff53ece0348fb2a25f0b6c3c6512d861642d2867d0cf00dd05f603f80fb033e05f2895c669005d44a637c878ca24f0b04892c84d106b240c41a4867923e219c20f41bb8dfa1e320dcc1bb0f1606e2891c75d0ef1439e17880e3089a0c7286bc7010a69051e0e7806106f6051a264c06b0991419684e886d91a221b240bc2f700c2073c873881720c9206e86b881aa0eb0ddc83a4817902e2444434488d90de22323f6c91f0fd9448603e80d9056e00f4046511f8056) (ReplayFast.packedGroup 6 0xa1c0ba817b169a40cc5445305a3120c2c205863525de10d42158beb135a2f04387870507aa0f5c0688bef050e05d40bd8b3f14e640ce203809520654c0e1a283f507d93a967528bdf1882281c65092ef0c5e18ec31c8c970e221c140688ca50dc21b8c27a828318ce49445ad8287181a49061fa92409d4b462431a830b260a4c1c977843517d626b4387870501a22fbc75286e109ea29cc5ea857725e13a96977842b1782102c9818ea5118d4c1e98291890616275c62c8bd10e1e1c14221843b01a231745fe86e10dc613d4275828718522d3430a857701321c0429d5305a3124c1c2188c5918961c148d7930518b94c1e5f58be30e0a46bc5f7930589d61b82981c30b25de10d42158beb135a2f04387870501a205ec5f792a70dc63f1459f828324a22f52338c84710a21e8c48e86710eed4c06033806502d54bfe03480d0a0630ce40bd9030a5fb0fd43c652fb8b064be63b58740a277139489d84e8a5ef1c9c1ab52f58cae19d2979c7210e464ac2978c6170c99492e1de924aa5df1d942188796a5db1e242305225a44a4592975c4ff0a794b3e32d92cea5d3225446f52e78cae487e90f86e0a5cb195c46b92e391c61b82970c6590dc1408e30a8577012e408c3c4853aa5bf124c252802ea23f007488f52dd841e0c4c16152db80a202aa96cc3b1046e3d9a96bc65725ab19dc90cd21911c14b4e3ad86d70ef94b4625084e4a33b467403752cf8daa1a2a966c3fd06d14b2e2b98650a593242c456859aa58f22b44854ea590ca05ec1eb4e939d4a3a4c0d08e1aa58b19dc961c8dd10994b0619a835490531d9c41452058c26481295fcea10342384a95ec4ed09e2420295dc6570ced4ae627a86e0a56f1b2433b4f7989ea179a7a6c3c502853b6e14384f51ef23b6c1bd8f4ca56b195c14392b389ea1b9a958c59d255f0d54956c851115d4aae30f8796a553187c2f4469d8d3a1d02953c28707b61b8c951c8ef10c1476e46e86749d4f083c91c4e4d8a92476a71dce3b25463a9c0d18e4c90bb217442a4e3b9c763b9a8fec74923f94a9631a864a91fb00cc03890cb11f93a56200845e9c8706940cf8e429c773a540d28e3aa547067c0d08e1c9caf068c72b52a18eba1dea94fc30103fa093294ed0df20e6426294dc2fb25294a6602880a6840b080c1028740a52f020417687d4a52b07d41265293a436101c052529181fa2202947c5050a16183c916528d8106152c444528b84f249fc7b3528985ee075c852421584b207bc10a5287809a4a1607582c7014d4a0e17c82c5250307dc152527fa4fe38041318f56a4ff09dc12e82751bed49de0339276a4fb195c33d527b8a22143c70f52798f361e7466451c7a38e12d293bc06b0b9d475e2a291d7097549d60198511011d49ce2f184f6a4e31acc129526f81aa00cc0d1926b00e149b62ae80d0a4d7432c046526981c2150c440514980824522933c30301a149967ed8e22a4c7037c03852618b3217623edc5990fb601c292fc10d07ca18f40cd525d81f203f470747db8fb6047a92dc10d0335496601a80709103017c440525780ae00ba92ac66524a71da43a05251864a0ffc380809905c9493e17681f105620a3a926c1d9020e057a925c33d080a0daa924c1db07ce0c0c222524787ce407a922c2fb0655490e16c833181d6029a194c33101820ca2920c425068a0faa91fc61d0142070291ed23d247e2b743648bb0a47f1b343638ad4a47b2eec56d86cb175d48ee91d8464a443184c910523ba2e6194291cc6550ced429e32a90a6a46f185c325523582620daa919c139078a0daa918c6130f1948be30985a6a45b162c301522b8202064a914c73b0d15489e2c285a6a44b0c14806522387921dea910c6510c9611948b9845ea43f19d490ec8db11e9486e07680a6a43321441a952178c1a16142d45215914e236433a87250b35484e2c285aca42308841b7520b878a0dc2904c76b0739481e25085aea40b160c2d451fd87fa1e328fdc33d06d947c61fe836aa3df129c3485017a07642ea515c76b02b20e72513c29d2005286e30784ff0c0127d6308818d0c052786250901693a32304454859c92f3198432f802e92cb16143004929945624a446188ef1126020c03e8a31144e47c44f0851b090a25943c3861313ea121c50d865d0d161b648f749659252230c4778a31144e24a44618a2b118e219441a89d112ca1bec4bc51f1945624a44638865118620d430a86f913a301fc03e808123e21e348fd8979057e0c5c8fe89d0a3f701fc04083f9080647ea8f8c74323dd259649488c3106a01f404082bf062a2592518c08301021b92507c3f90f19281609f836e937704cc2d44993862e0afa49dc30b0e2524a65159205140a283c317893b0c0a180439887370e761e5c18589290e261554324492983b60c2c494808300fa020438580d113261bb473980ed0c99264e0ed86f50f1a0f7c90391a8927728ac90489f50c5e01fc03e920b23e21e5c375879914621d0c3c6879d13a226ec1fe840110c6264c49d87ff241f04740d5520d90720b02905ca2b0ab61c4c18591f10f2d482651591f10c5e161430186010e8e28ac3cb81db0616156c38986ef0dd61d043c683e5021a064c903c4010f3a2742502d20500fe020c8f585eb0bda27d430f857b0b0228143b185cd0c92132c2d3520580fe020c3058613141e))) (q (ReplayFast.packedGroup 6 0xc544ab4947928e01f404089df0e021be44bb8a21143a264415f831512c126460418081105e238c372497b8c5e28324a3c07d0102251c4bd89e70df228d44be91f50426483447d497b8e02279a4a3c97b128e1bec38089e323ea195c47a88db138a255a4bdc07d0102084c1608833105e212c47191f513221c9c32a835312521e641d292d312f52646040807d04260b0441788e323ea20cc46d884b138a19dc35c86bb0d8e24a44bd875b0efa0e941a983350f3a26449a9894e92f728e437c89ea928f25c437c897b23ea195c47a88db138a251a4e9c3450735271610892b69323274c37c89c492db25b43c389878c5e192a4b6c991130e020c03e93e31186224c28c896d0e3626629f1c98f0f0e01fc04185eb132b187c3254991931e4f8c4c5878700fe020c37e86f910b215cc4c889950af619248fa861f11f223142f753e380fe020c8f588c311de4f8c03f808323d6230c477889300fa020428d848713223f2c37b8994a7c7261c37e86f9132247d44ca53e1874a11924b6c99912961e644cf93e1132a1bec37b93e312da2644419820f0d92236c91c904d12514f869f088fb10724f9c9f28928a7cf4f8447c88c511ea236c4a5807f010601f404086590d860afc4b686ff0e0226444c38675090a121c4c5922f0af616142f6898ea7cb1e64826899ea7c347d44c886ff27c225b29f1c07d01021bec37b896d1322083c15e53e180fa020451888fb10720afa9efc3f707d53a9e35f8ea6a7bb0bec12853db91b2207a090c59902414f66014801d04591f463e880030022471a9ebc3ed07e60fe481353d58706093a9e9c1f5049d4f462819164a79f1cf435b53cd8cba1bdc34653cb81be1e829e4c4690072098c1bb80750f6a21f484384b7017209029e3c73f073d4f1619f83f707d94f0e23484b8a78345b40b953bf81da02a29dec2b121cd47662ad83050de61c4a3d0d1d90f414c3e0f9930ea4fb1d8c2c5863d0b993bc602981429caf121c93e4e459c8a395c77853bb8c2616a29dcc0f30c9d4ede077832ea76b0fc41629010a38332342438c748bf7043c2fd5077a0ee053252cc1ef05ee08ea52bc0e92381295652a8a59090e295a9d9c2c50d0e4ec60fb822aa75f161430153ad83ba48aa9d5c74108ee4ea6333802ea74f11ac28784f6a7031bcc947501d83fa407278fcf1f04be4e029d2c0dd00dd29360218673091529065208a4d14a6084452c4a4d8416083c5314a41948229341098a42a747037c03753a180ce0e5c1c990510e821204017539f853a0b829cec2fb04994e6e163805101454e6630e81c0a70f06949c353978c3216b29cac57f0b354e4e2fe8194a01b0f7c8065297a19220b494b5391818e02f4195538f8b2a1d02722c1a5033e39129c6c06702dd4e2e0ea93898b7a05229c3c2b701194e16169937ea707074c728538184b23cba9bfc01b004a0d8c113537b834a4dea9bec08103e600629bdc0d7011d4de63b583a2a6ef18b40ca5375823e1f743f8537380ce05aa9b8c73b0b594dbe1bd8908a6db0adc048519ba336220a9b5c1ef04754da61fd8194a6cf22bc428835aa6cb1c7c3bb536383e6419a9b0d2c30cf9204e1798812a32b09648ca49c7938e0c5c4fc445b88b646429afc7590ef14d760e381eaa6631d94998535b8eee1e8c48953599106428c35390a5001a0522948c65b0d193bae39d87350ba538067008df69ca30bdc87d4e3fa08a0d6a6eac7011ffd370e6e18eeb034639426e1c1a5033e38fa6e0c46d09ed36de0e6929093e71d8c4f94db59b6a370c6d981a11b8136d66da8db7034637526dac1a5033e36d29abc2130cf9476600b800723b125361bb894ca6ab122c43a87b6934b26944ac53538ebe0f043be53518dfe1e329a7c6d904594d361d28fe6a6971d7c1e1877a9d9716dc76551c988d247229a4c9830422273278fcf1f04d63d4a9a3c75d13e54d161088f1aa68744fc1a9534184aa09646ff5219a43248e299fc3350422195491c875520d527ce03580670b06174a4d2c9f3046e2692501c3c91fcd26a650189a9046e2572700c2551c0148fe203923ea67b0fdc3c6533b9bb609846ee5339818e02f4197533784ce09e4787533588564cce1fa84609d7b3af46e482671d6d4cc6034806708760d141d1532f84be0964795532d8dfe1a4a995c06b00d24ca632d86b6a64f01a40338431073142563dd888321291e863d0823ca64b1cec39f8206a6470ab4153834526430fe41f6531f896e02e411e509f8aca427c44e4f199e32097c78a531d8a4a4c6e23985028bf717ec0cd5319a0a2092a190c44904ee0c827e8c3fb1fa14c5e2f18180a62b12043a05313817a11cc02a802ea62317f42ea530f85e6090a986c10b0b8a057a985c4ad00a61a42984c64924ee3ef2983c5770c994c162039303837e472c916c101033540ce2ad86ef09021412811c8ef0dc13a967e5872391de230a390c8e3108d1c7e3a6874f0ea21c8c390871f0f321e6c75288fb11f22194462903317be31045038ca125de10c430f862f0c7618e464b87110e0a17a42f380d1194a05d427584f518ce408c550817b26063032819d1890c6a102c819930525de10ac5f18bc10c1648b40ba83d6a60b4624205863518962f44305922d087605d41eb8bfca0674624185840b260a275c62c8bd10e1e1c14221843b01a231745fe83d507ae) (q (ReplayFast.packedGroup 6 0xcd42bf92b0aa3b013c11354cf805a533aa8dc309263154663458057044d545e098836eaa2b16347eb55138db223c291ac3c5246954462ac8506aa1f16343a0550d8a9e141aa85d06d10fd54263d685e8a9370cd4105949aaa0f4b7c3455505894a1a3aa81c5590a09540614186e2a9f31d9ca7c502fa05e3f12a7fc4c709cd53f60fb94daa9f7196c3474a2b877e28aaa7cc4c70d6d53de17c8460a8b7179ca2d85eca9eb224c455537982b24de2a79c57f1f89494e3a2865b24a52f363a8874d17992dc65b883af07622b325b8cac907722dc2a78c61d0dfa008404e84ab288953be18a82baa9bb53b4a33d4dd074e519aa76c3b5076e0eac56f54cf80521654a6754eba9c60faa7e0cfc10b29516e0ba945aa9d3196437154e78d9a1b145d954e5a9c60fb2a2dc61f28b5538e1a5834d005d49a60419268a9c3033c061832aa8b7516ca6a54df8856117aa6ecae707662f4aa22d4450a79536e17c82a6a9b310ac816830507dd28361f58a0d0e81535e08f906f03cd53562158796a9a71cfc39b843b073953462398504a99f1d141a586610e8153361e4877ea997400440154c98da63faaa63c61b298b04cc2d754c382660702a60c20b06a552fe0ba8fc4a97b0c2435b54218dfa5082a5dc7450dfa3f42a5cc1fb044d52de1a2843b07d952d61a2843b07d54fae2398508a55f0fd49f592aea9674b0c91c5409a812317aa58c6670e8152be80e83eaa95b0ee4568500f87e2403c1f654ab87560edc57154a98e7a0faaa53c05700a616b29edd3db04f952964259478a9470d141f954a18afe32662be8c98a93f084c1088abaa93b156c283540b890e502aa4dc3a906a548562439214864f030c0678326a9330ed457c54978b7a38a2957c42b13cd168695785a0a7f34fe445754958e6e1e5aa49c335227e4ff2a48c3350eaa1e8aa47c2371e45523619a8352a9174b0c1ad54898ed20e7aa43c5ff0e8152163b384c70b99520e19a83a706a5520619a83a704260d4aa3fc51b25d219eaa3ec65720454b8e1d2877e911f146c971888ea8f7013c0555479866a0eac1a9531588fe4c52a3bc23701163992a3ac08b0a3551ce4288358a8e30fd41a2842507d951be02780a4a1630dfc85892c0a8db237c4708851115a0d64a35c7290b3d51a607680a4a8cf0ea4580546590a60dfaa31c3b5076e2bf2a30c3b715e1517e1dc8acea8bb084491c545b8e72402aa2cc54f0a09515e08e93f8a8ab10ec3b28796a8a7121c80a545188f2155c282544f89be012c27349e793ce1e5aa26d00307d6076c0ca48bd917a47aaa25c7630e815126061850aa88f0eac1db8ae4a88b142c2a7853ea88723d446d92f4a88340d41ed543f85f20ab2a1ec02900560ab4067850aa84f032c0669426a3db23bc8f6543b804208b2a1cc3b507562f2aa1bc11306a950d63cd8c5ca86715d406854318b1a00baa17c1590b9d1206240850aa85b167ca15c8ad11bd50a624084730d15509e156802d0a1550962c7802ea8471cec39a85cca8431274967541f873a50760ec81070329506e1048690a833245482288a706aa505e394859ca82b121434853eb88564faaa09c195264150462b98648a7e31d549f8540f8cae2712a06c58f0e81502e2bf91eb1162166aa04c3b3076a2c9aa03c84b118122f645e920ea80b1cb43c653c1a78205c2a01c32505d1500618282aca07747e481d90b6a7ff23b447a86e6a7fb0e9c96053fb87564b029fcc85125814fde25593f584461a429f9cab7023a324a9f8c8ed11e94fbe24e8690a6cf4d9c2d053ed83fa0c0415653eb8f2e1d848ec53e98eb21e5a9f3c10102854f961e5816ca7c71aec90c509f81c2427a982c61726094a2e036928aa3bb15248ee516981ae45a2841c1cf2105458607091608fa7073c3e9509b81c2426a090c04102414e1e0708568a703156c9c0533781c64e1a84ac0e1212941d6131907486430bc41904f19a66e3c6296cc6c525b14a260309288a7bf03740f353d78a8e18a28ebc0e123ad497e0f1925ea3ab07548ea51e185ea47828ddc1dd2375468e2af91a28f5303843d453d58e7a4f5a9cfc6fb273d4db601e936ca65f098c997537d80c24df298bc1d1262d4bae30792eaa5f71d1c97d4215806e08528adc0db22b5470e30b91c2a76703cc19551d38076474a146c2f50519248e07289229243038c490491f80c6247a4b8c61112e14e9e0ff93d4a737015c9d9537b8a864e9a9a9c1dd272548d62029234a5a703ac9cd52b780764dea949c0ef248948ce1fe9232a4e31aec91c524b861249c2906c0ed252514be076852ea0170fd48055027867e4f7a2fdc1dd0bf54036181900c9f9b04c49254a1d87924a82508c1dd23692836378902692f70c047e64975885611824b8c18d0c0925b603f808123f1251e2b08897860a0342372c96d13c6225c372807f0106187c4a385eb0c5e28424a3c9470f0e020c03e88c3112625c244bc9e30c3e01fc04188970bd6230c4498a0c912f1bdc37d89e312da01f40408a0d112e20e4317897b132225d2506c78712da251c03e808312e1279e39c83ea93c71e1c325499184260b02372c0830102264437249df83ea092a4c8c947010601f447c88950a32158c4bbc7870ca125c628c89618ac619424abc6d926bd251e0418081128e1bdc37f86fd13c6279c4b886e500fa020447d8839057e) (ReplayFast.packedGroup 6 0xdfab3dc915114e4052900c3f924014c9e1df9326acf31284913567789424b3ab3ac305040a4c8ab39c6b32bbd59c6116822b2cdf100c19e83bd06d54cde01d9336a12b151484a51e1839e4782aeac4052ba94fde30a92caa73f1c049fb51ef8dfa47ba9b6c3f9273d036606c936ca5d71be497551d381ae474a0c5c611031558d637f9634ac370fdcb0d52278c1a489a9acc61325494af604192bca2870bcc8a1507d85de41f229cc05f26b114de29c87870a6d0c8617887d510860c82b36c1c72c2159ae40c87bb2cd301bc003823ca38f4254353890d002a00148e3566780924102b2cc32506460342b2bc43308c159463059650a7d30c2c9f44bcfacb2595c5e756658b0205ec2f45659acca0f24b2c56659fce5966b2c8bf0acc746249528435086615543c580d101e61192b30c11d2175597e201878cacbb0c14ab283ef2cb704340ca56598f322fbab2bc79d17dd595622f9653886a10cc06852ed88660bfc97656518c5e1932a6fc3f529bd500e04a9402ac9f05741cf564d8a96178c6e0564babc25032b24c151073d591e07480a6ac8b197c24c868aac871cf439a839cac831fbc3db563f8d621d02b1ec401239558ee2bf859eac731da435b56378b0a16240cd56358cc2086c34656338692066ab18c02f03125392a87c76b2a1d58be099864b037217ec2d4562d97360ecc5825461a8c22e1ab15d55b175558a60fa904aac4f2e341db8af6a4ab0cf492a42bb850e0aeab12cf3b1d0e0ad47bb562380a6089ab10c3fb2b5956f6428891d0eed3dce316864a9e4f12642c385ac9e4b397479882b31e4939f60f183ec9ceb39d47b98e7d056a3cd273acf2705620adc73a4f279cbe0acc79352f9abc24be20c5c18b2b790aa617c82a8a5f3162c97c561f850e0f52af4c65d0d1a57a4b0ec0570d15456e01f915a855707dc15555198e7a07e4a8c561b867e0daab0cc1db033547a601491e8ac2f11cc017561588e6584e2ad8502ac2303e40a4560fabde2ce2b02c47f0a0550c603381df021650c40af55158e8a58143a2940d2a29565e39f873d2b2d3e1e7028f8704be3d8ab06cb2307662ed2b05c15920964824b04c3070499581e0d781729b6f16f46db5605867a4be2b01c6110b26062cb0195030c0d580e30895c30c0614140c58ff89933559c64c8c84ac03061c30155d38ed257843a0532faba637949978f1cabff2e9cafecb150766310aa04d409177152b6a568b8b2bf70edc57a55f9841609f2afbc20b216d57d61cf95f382161d02af8d5e1073557be5c28287177150363b5940cabdb1a3439e8368abd704a401755e98cba1bd4868868cabcf0d041a1802eabc30d1caf0511780a2445aaf2c1e102e1578e0a8816aabbb162cae155d3abba574aaf0c349005d577e184824ca95b0ed4a5655dd84d609546f755db9c0e3e2412f8f66abb31dac2c783490e81573eae78c38a0971dac82555d782b20e62aeac13106e1574e7a8932f1bf157461a787408fa3018c3e855cf961e0ecc5d0527fa4fe09ec13b82651bd9573630b9152ab97040c0828740ab931bec3c655c7976a1b0c5dd55c5821e1d02705d5b71ea2099c6fc49199c16246474655c38c221802ae0c1090ba51f4e0f987d2ab7f0344982c095260956f62c98602ab772ca41d98c60ab730bfc19755b784c209e46f755b58c62193aa33cb7128cd56ce3a295b18df656be20395aca8cf519c5bc8b97075a2b72ad6c6170f1953b6413880296e353b45b85175884e45d2ad5c6fb0c2e3ffaad4c407012a0c9417255a78036009c032806b095e13824b8c9f512e256962c88504ab47006c013806500d612bc27255a18d962b12acfd24d02d54d869b08352ab3b1af43638bb2a86b1e64a1a559b96d2084c5da55998426084456355978906538aacac6570dc1564e48a8776ab23160463e558f8afe15f464b558d898e1392ac5c79b0f322d32ac4c6cb15fd30ee2bf857d1875561e3cc8c8eab0b1e643cd8c36ab073324ac0c79d18bd2afe1088abeaaff18d491b557d8ae655a2abdc42b231155e6615879d18f555de5b68213177555d64ed95738f3a28f2a9ed53d058555c68359270aa9b0fec21f818507d94aa63d692a8a9031d5caa69480aadf2e5cab6c79d177555ae61c879d192555a630b8650aacf15fc2c08c7eaacb10f418283ea8e471c8c7e255638dc21c8c2f555618e32417aaafc7670e824ea633293a88ce31d44338555d892a16b2a57c43b0eca52baaadcc4d07662c62aacc485298d555e26384deaaab430c2b25443a88654fa94bc2ed252d19c619a83ab0f464b24338891306a619cc3bb5343866a0eac9a1555385060aeaaa1c8d9114e4aecaa1859caaa34ab42cf5509aa12211aaa7d13f06b1242e3ab83351215395ea158e56a5ab1d649af877b0d720e9496a4517a3fe145a3d9c7b311ad52be1a294af13a5553619a913e813b02749cc554b8b02552619a875711d9551e0ba81bcaa8b1b5c4785543822608241b755418f9e222c9bd553f8cae1b8aa9ec83911c1520ea4192c3257554ee10992d6aa73196434cc755046e1a62a9bc163037954d632184c30b9d50ce2ad93150a1515b62b69432aa6747aca98c7230dc10b8e03582e2aa5f00b42ca552d89861c4aa95c59f28564bd2a94c4f50a2d549e109948caa4b11f42645523a85619f2a90c33f2469547e18a871ca563)))) (q (q (ReplayFast.packedGroup 6 0x7840339765173a5dd2984c0dd00e12e763c2930905fe1182583c1130f0a1d0c3a497a5074a05b4bd6807b160e0564a33846508be0bf4bb94b078e861d1c3a48b0718fe0edc5ce57738e5a1cc4bb9918aaf5b1664a5e976909b213746cc57abacb21192bd2d4bd0f065e942cc97a92dce3662bd4c78309ba1942bd3c87d11655e963c18651297a5e94a5e84dd0bb2362c45981650fc659b469257a589ba34dabd1c18d28e15e86b2c8460af3f443cb4f579d8f3231f2bcdc29d24815e6632a906ba0d619d2984c7831fe60c2c984579798725e563cc8c36af2707bcbc8c2ef04795e3e43e8872af1b1494257576f89ca139cbb7978b8a5a478abc4c5c92db15e1e26584d11b315e1608e8b9aaf071d143a1874917620474556578199d6133466f577f81c2437abbdc7430e925deabbec7830c6e192abbdcba70e861d1c63f811d15455dd6bba87830c96194431b8fbcaef3324c35d8c8caeef1e7462a57758e5a1cc4033806b0ba552f63a28743297a5dd458a8b110d8e2c4abbac7450e865dd464f86c919515dd63a286cd0d963272bb9c4c30ac21732bb8c30901a15dbe07680e909cd52f6a5e84c72ed95dae0768650a97b1cc439685cd0ba6078435c872f2ed215e42a9976b297a5db63a287432e3d5dae03380d0aed31e0c32857678d92324abb2c7832ec715e4328569580825a52540c7470e9230b45c5811d15015d863b483a2aac713d4ab1575f866e5d7614383daaeb70a74151822aa85350a428250bda17a57e2bacc3e914222832babc10126a5467e3a38407233d5d5610883a9066a4b5aba9c47f0bf2142a90fc65709ea487aba8c04d01555d3e37f822125215d3637f868cae97186425385a6ac97592c01757498ec619143cb4e7d83ba39f2ba3c58b2c090dfe11b833906fd315e5a58c57050e2fe2700d7471c0237aaba3d74704be096479b57479e4609ac7ab574580ba037c17680baa12311341789090ae871e1c3c481beae8300b4012801f07f653aab9fc1f523bd4396b7e826b21c92aa63638aa8ae7b1d1c306878ca9af03e40e394d6ae77182c30b8194ac8f0114b235739809e486a3d9c57f0cae121c33a84f50f655cb62c08f78a90f521c1f84ee58df60a741f783eb0e7a04349a986f49c735cb471c81a31dc95cde37e8692ae6b04040828602ae67186c2d6573186ea5ca2b97c7850f0606f2b96c1a51c715cae0d2819f1c655ca617b8240ae4f07d41ca967d860e092a9aac03908d6144c9aa8ee981aa01ba757c7130ac21e5a755c755046e59f2754ceab1d5e3aa47c482551ecd3abe757826d04b63d42757cf2b04c23c72755ceab04ee09c41328f1a9d573aa412b82691ead3aa679b8f2304ba3cea751d6530f2d393e30c85ae9c7b38f40d1819f1c9d38f671e81a51dd13a6674c8e209c97392c70a4e9f9c4e3a7c0d08eae9d2f3a5c0d08ea89d333aac0d08e989c973a440d08ea29c73392c0cf8e38ae4b078428385050c5a00ac0af571f96365c7c58f8b290d762c8ab91cb1f15ba084c56357218416083c5d84b3d8f322c7258dd7212e462c743608b1a96572cac5ba820b16792cae108820f16555c8e35e86c716415c8636286cb0d9a32e2a5cc04929715c7eb8f8cc10d8632eab8fc6bf0d92331ab8ec25f1cdd5bf601b96fcae3709e403b571983d25c5e4048840ae2b00cc0465713806600f46f5571181fa0522b87c2ff22295c3620081beae17081415257098ab217f498d570783b60f9c8d457058ab24c6a89bc1c7226d5c0e0fe86a504995c062f08194a1cb439418e56ff85e241e2763c1c91d8d5bf6135806eadf720240f556f98b6e1762b7bc46d0a9212dab7ad13503d54816902861302e6192c0b585a9077e0784b79c10b02bd5bc62a794d0addf184c32856ed86720f5ab75c08100fe38d2b74c02d00560d3c23b50c5838e431484c506181020bb41589060adcf13643284efd83de08f277dcefb0b6e3bf2b72c87b0f955b8e024822d044e5b8637f868aadbf101c37d95ccadbb03940f3430183fa0c0412556db81de0bec19756d98aae11e426456d7910a12dcb6ac011002e419aa81c4732a05479627f91e4ada7182c3178602ada30c2412856cf823a4b02b31c6352cc6193ab66c15902e12af63be8b53157a1b345a856cb8a86159a3bec6b926bd1d763ae877cad93579c017812506d55b1e1fb836ead6b0ef4b635629877a0cf4b1496b4ad8f0ff4b62c43108bd5b0e09c85aaad83156428152558e924952465c62502fe1fbc46556bf885e118ab5ec58f0ba55aee35984e4ad730efc23156b78776410ab5ac3bd2c15577631e95dcad6740d42f456b18bc63bda9e5c2ef27955abe1fd83ed0e663f4437c870120595ab60d78194ad57017484656a9a0a2093a899c03501f6067c06e913302fd29362878a4cad4f07542da9610ad4b15348b856a38a8a16dc8b8511381e201940f19112ad430c04068569f8a9211b425a569d81f607140bf51878a26461ab4dc1cb27bd5a6608393528fb700d43ed5697839a05228a8c1d522a15a5623496938b3212229d7c60d275d4aae20592aaad2308449f1568f894247ce37f92ce93eb1ce439b818d13ea0fec8f9568d87f60fb2b45c6f30a0926ee30d89baad131b74389513781ba44dab43c61b20415a1639e8735073d5a0e19b87a2ad030ccc3d1567f8b7a471ab3ec339081a) (q (ReplayFast.packedGroup 6 0x5492c1acdb302b20dcc057854119da05cc1c783850712387440b8e250a8a388403b95250f6a1a54c1a481782aa019c40b80c11f79205e0aa806706e6205c6d98173071641f470a5835a10e5ca283ec0af01721504068830505fe385c70c81f304be0e8411d48179c2205440aa806706e602dc2a081651c36112c2698e210a9215347118e2901a20c2418282ff1c2a385c70c81f304ba41f440b819d26a6383ac19c4d31c4160c62a38e2900f63fcac0ac26f04b2386c1c58e14a4af11dc92b56cb80d233b4b7e806f1c2600c40fa8039005e11dc70f40e781ce018c2a18083113a4294b6597030e3238aac03c0e500c6150c04198151c325c0cc189807214960be3ca8e28b02b0194077982f1c52605426d927b01de039403185430106159444c889f1112202417581eb088e0cbac17c4db24f603942a18565305e2272c18d0a32d3e60c4c158e28b06360c40e49802b0635c0c03180830a860394444889901ca150c2b284db24f55c0e17582ed05de385cb818e14b05f428cc16d69f305716cc71358298562385ab6dc037304553360fe81f505be03bc8808e2b2c6a5b6ca66870f2e3d5fb60af8e0cadb707f40fa96db05bd08060fa8e13305207f426a8e2b0402133c34797bf304e5fb488058279c2e384c70c82df0562609ac14c20103fa385c10480ef1c320b7c15884d5099e38ac34797bf304f09b456154979fe6525a889c54d222638a2c05d171301560964439170b0470384037582181ce1c642b4581f93be384ac0ed5251c41606e2ac9752a6c744c470751a781024d8a847c241211e421c00191a6ade3147cb7851138a8a444c71258198bfa4022c0bce1101ea60560e498139fe638728cec003001e4672c08c0771b654c360af930d02121aa287dd0fb1c19603e94f8e16b01b113470e580b89b2387ac04ce11300f072c0e498059c52600e3ca8e1cb003059470d57ffa02e42e2b8cd0e7089a0724b8c46a185aa445a34ec6a10d395ff6203809503815fee2d489bb24555fb6bf684430d665b42749ce391d2517062e085c720a120f6073883c9b7f0fe46df57f999b25fde2268cdcafeb30e4545811d172d5fce2e58740a413578490456018c225802bf8c581257d3b0ebf88ec30a263892bf8c5150a1e388abf7c3d105255fb6ba497e6afbf352c68b8d452fbe340abf5ccdf2f1a338abf3c55f2fcd5fa63a2874903ea08b2bf3d6730d6600b426457e5838e16dc0a657e38a8a15a2bf0c0f90f4d5f7e2db8632afbb015c25748fd81aa23f2bedc04d02855e3602887450e8e5e32becc05502855e36239978cad97143cb6557d781c215a48768070afa72c2458f97d18bae2c422b3d0c30acd5c762909450abb7220429c9519802a12d26f2c25b1e763d9c12c8e0684b75464133825b1bc9546678e82731bdd4cee99d8f2304f6378299dc26f04e237da6dfd00303b60faa6ddcdbf267636ec1308db8a677099c13c8e629b7f39fcb8e8dbe9fa749fc70595da9e3307742f981969bbf3c6499d8dde9d7b546411449d18afe27442f34dcb9d7a3f4c6e5825f1d755f0e08681929fa73f4c1308dc69c033804be997c32fa23804be997c31bc55f56566949f15f15f4e700826d04e6096c6f657d184c23782be7c5230be25c1295cc65925715f36265868aaf9705ec95353438ea24d0aa6cc3f529b15f2627a97c7811639ea8fdc3bd23f516762be85d70b393a7e0bd8e2e9c8b391474f57c5894248a6914922eaa63184c90352bf89ea54c42f34fd384ce09e475b4ee18e023f4a750d0350bd93a3e95f8e8e9c8f391c77081a31d415f0e133827904e63c6a0bcd5f7224a0aea0bbc17702f24202724c1a31c913a666e18e98af831d8435b53cf8e724f3abdfce130ce6387abdec1a103cd5eee85184b6a21b0fd41f7491f923e443498b434f805a00ac1a757b98b0213d4aa488f50dc14dc630c84a726e247baa58c76129615e8620397a0af6f00ac14e834d22ca400c2ad81910a054fd637f84ad27e94db614e83f926da5ed617380eb01495ece330821b23dd5ec67fd961b00a65d6abd7c79918815e763a287492f395eb66bb84cd1af15e9624392f4aef7072c0f557658f3a2e5a5cecb9d17415cbe3cc8b94abfb0edcafdc79915fd5676ace8bad0d822ebaa5ec1f52ce54b2eafe83b52bf52e762438b9a960f0abc11444c38986174a540c0e101be35f211fc1ef04b208fa475cc8904222c3a319c1130f061d0c3a48b0702e605ac03386330c96078454083cb0f0619447de82ff11d52a063a1874902b20efc5d3879b171523ae3c284610f06192c32885532eca594a319c113160e05ac0b987830f0a2a0447581c12e5e493408387430e920f2c03387830ca2192cbd280ed0c6618b48ba961891d723ac5ce811d2ef61e645504a8182262c1c0b9816b02b20efc9658a810f365dea965c113160e05cc1df816b02b22e742cc94bd0e8a1d0c96597af02262c1c0b9816b077e05643a18211162a1e6c57a52cb8f0a1e0c0e0808525961d143a197ad2f5f327c3cd8c3caf5b1e0c32885630e864ba4612879b18d14ba628e92e90cf95e963c287430e920f2c230815700ce1e0c328970f0c955e7616a8228aeeb1c9c1a948eb8f064a92424c84910a91ec63d888ea973b2e743a3874318ff5e7463f577388c20f2a5cec113160e05ac0ac874302e61d241e587830c96) (ReplayFast.packedGroup 6 0x602c327463795d60e0c1c382710c6e07f4b39463783ba383c70e86371c2d2bae13880cd0196092c18081ff0402385c710929d1c1a389c2db94bd03c6077470e8e0f0c6f0fcc1e8863715d552f613883010196092c0ff80cd0402388494e8e0d04a2277c0b68e270b6e173c327904d09b21374c318b15162638aca7d86c7304d4a7670b81df03b207840ab8e1d1c1e0fcc7148e2707a216cc575427184e238340ef8e1d253a52f2138c27130be52f2138c0cb04a21acc065824b297a38441808e17010207d470982510d2a070c71086a51c5609c41368e1b1c32389c2db98631c4a03942a284bb2bb6220c17a86a71c3a05240ed925cb0c7032c1258e270b6e094435883011c2e02040fa8e1303da1a5402f84d91c3e464423480432786116443f801924ba61860ee8796b0bf6184352824706e605147088e2b30c6386413b826d1c36384c0249671077a196c71396e3099e13647108e250e32617ac30c0cb252a0944709837330e638ac138826d1c36618470c58739c22136c26a84dd1c4e387c7108e252fca3ff4b5154bd819636ccc399295297961cec3998798d4a38aac3bc32b1c3161ce6d980cb04e609ec7098e1b13be0e2c1c38e0d24ca3842b39c0cb049a59cc710824b06e61a540e18e2702aa38342db814d0fd61a9c44387bb09724f0c25d80091c3e151403a8e2509b236caa5ece1304e609ac8b7ce2b22de386294ec40b1c4e032c0ec8e0f02aa05944ef825104960c0470d8e130d4a07fc70b83f31c563fac1e882710eea2bba8cdc5b323365a928b7c0cd017e032c352917f065e1c4c94f83ff22dd49966d980dd1c3a070c06580c519da61dcc3c827304f6384c70d81f513be4a6ca5e838d07060dcc34a86ab1c421d04c398e2903ba383c92e9131253a1fac3538e1f110e1eec92b80710b26002448184b71c4a15249325879b0ee36cc06e8e1d03860334065805d19da61e41b989011c2600dcb68824b060201bc34a86b10d6607b470b87b50f72414471082f52ee2209c726854d1c4638a4ba981dd0dba5fbc70758799b6603740e198791c2600dc86e806f1c1e1ed40ee87e31c520534c3dc5b51c4d61e66d980dd1c3a52f4710987300ee38a43da81dd0fc64d8ac3bcdb31c3a070c0658e1905e23f0c1b990649f8736cc13c8e1d089a0bc406e89df1c2600dc87282af0562385c0fe8fc31f660a9c71086950de639347115875adfa384a832c0dd089a09e48328420b0e703740e180bf019616f42a687d105e20bd470c8e1730e30b14195586f8996387ac36c3730495525e0fe8e1703ea384c012986d0d660c7ca4b8e20b0db16c4016986b300a3882c34c1fd1c2e07d470985b1005a0094c348ff31c5216f471086b330d7157c264586985da386418f85c0b0cf077c0af5835870e60d470d586585e2386407985552201618e0b6986181de0bec1df832eb0bf0394bf297e311461faac2ec545006e608c3df88a301c21c542b4577b81c25deac2dc54308d613e2c2cc3090abe1c4ac2bd1d91c2d61560069098b0a70dec883881d110e16dc9e1585189a638928abc44d03d5090e1e88180801f074c02f837b001e429485590af0026090a007c00d001e455a77ec2591df9613e0e381c9302b38347fac3951c390c7e3598e210d4a38ac06980c3017e03047fa8db301e2112c7128e190e320bb4158826d063e211445197e29feb07c410486b31c421a94715869501a6030c01b827300de39343da87b70f7a388c4138ff5101a210c70c82ed0562493c10b831f0dba5efc38c84731c4a147c2824ff581e638947fa8545261b1acc7104ff59c2203cc71280d3017e00dc34a808119da4c3471091d70b623fd417a8e1d0d561ac4af98e0d300b16f4c1755f3872a057c08495f29feb01747fa88891c1a07140e48e0f1c3a0e54926530d81e6389401b98230d2a1ed4843930d0d663852986c1f105e6096411e51c781de36cc01b80f31c4a034c05f8ced0172150c2a285471c46388471485c92db24c343598373302a385411d9071a0e201ba2e0c0ef1b6638440798e2501a60304c028e150b82613412645c181a603bc6d980f31c4a3844c028e150182471c71085c10499471e70880ef1b66071c02e80f31c4a034c8e385bd22ee38a43dc97713005170606980ef1b6603cc7128e11300a385401681c7018633b426485b10b8245dc71487b5119218a2c26cced0a8615142a38e231c4238a42e096d8b00b02040e382f304b23fd47288547300944be17682b121ca44bc86457ed8b6216f4bf6584b83963842c24c30d0ac6611e03d80f4b08b17247144fe18a8e3f82c21c0d31c4a03c42688db32e3638aa225c06501de034220ec373079a10ec70e844b08396106b4c85fd23960fec831583d9c5260acc1e583f833a064ac1ece2910fa41f406984b5307600440048e1b00e20e2c1c487b91c2a4a2470e583b80da60e61d28172a2c703cc71280d31c3e49ec8b190deb06f07241788888b06b09ec25b910f00ed5dc604082f5214941f60aa806706e6150440b8db3306a41f4bb88e14b06341c4120510585de0bcc70c91051c2d57c62a6982e902f57c471288171c3a134c710830b222557c60b2815900ce15142a18e211c4611e4b6c98310ed21acc03c95f0b06b01ec0ac854119da36cc0b9838b071e0e141c48e151c3a60d440b82671c4a38ac2a28e210d46))) (q (ReplayFast.packedGroup 6 0x12dc2d986951c5247643ca8e171c3a02040e485c7889a5bfa2b5c2350ad638a42a381cb30421594715850d0baa1a8c2f096d90b6218922b5c8d508f201ac11a856319da38ac27487190ad61434a2890330baa1b3c36e86f30dd646042fc8e131c2e01242e3986b0d5e1aa40fd95e72dc5171e024871900d633b42e392f92cce07ec3a0924b068608bc70a82af04c207cc41e48d5846a158c035830d09aa13346d980f51c3e437c3dd8809302e3fccc0681ea908b08d42b18e231d8621062a185648d9f01ac36784d50ac60c3442046cf8ac601ac18686cf1083605c86246cf9c5609b4104806b099e387cbdf86cf1c3a61247f946cf8e3208d42b1844d124220fc420884511aa202445186cf26ba15ac34a8e0d2f123b0a862c563061a36cc07a826b1fe6603484d508d8abe003c31f507b85fe42d283bc26109ba38aa82fd7711c2d296622382351c22072c83d977a949b003c526911b1c2929362a2823500c6003c2b082ff0f2a387406888bb85ee019c70681d306f64ce4223842110d221ac3f29855017518fe17f844a84030204158905e82b714e425a414786f641dcb9440b3a1be387a007c15b1c2a051c712800f0a8e38a40f18e1d03c238341bd8e1103ba497411a80b32189003e0a38e25038638440078e1d03be076c0f18e0d24ba38a471385b502921fac45188bb12461e642ee400f828e389411a8201001e38440ad8e1500c2070c17b80bb101207ac059c0bf0196111c226832f1c31003e0a38e25046a056c70a807f0166383c0ec81db03ba383470e8e2930f6003a138d0a50f72437a120d0df0473133470f423581ca3842100c695048238841008db309aa133c7158e1f04e2090471081471c4a056c70a8061038608d4b6c85b1047202ec44488cf1132159428685d50bc218fc3128e2884730904710847902b6385417b82f31c3a385c0ed81e3270108d60a38e2502b6385403081c30196388c761846b0aca227444d889910ee222c4448a4d09f20bcc1778e130dba385c70c81f7058a0a9a100ca5902b6385417b8239046a387431b820094b30904710815b1c2a389c52c8e1f099a38ac13392890006423252cc15b1c2a01840e1803921be42343da82370fc6222403f800d1c1e42640ec8e0c84e3020c03f8e231c1e5b640ed97488483051c7128545048238340ec8e0f00fe070c0ad8e1500c2384407281df1c3a0bdc05d88cf03c238a471385b327ad09067138e11028e38940e180e504e21fac3f288a3100e4474bf1414782b638540a38db31c22296471590f704ca386c0b28e2709a609047068e2111061a9c13850f7828e36cc7088e2721fa1fac87b8e0d306609c60ad8e152fca09c48bc50f7828e36cc0b2936314b238ac0a38db302b6385470d93891c1a077c70e90f72e614e260a2816ca6c7207487ec8870483296471581471b66056c70a84d309b2389c7108e1f0d2e4f0c2d985b7048238a287bc697306529660a384dd1b6509060f08e0c828f090471581471c3a077c0ed81e31c22383492e8e2901ba135c2688e1f1c4200e487b938a828f0904715815b1c2a070c06582f7028e38340ec81e11c1e38a4708807f01ba296470c90fd26c6200c0f5536382b6385403081c3111245be2a684d11c4143f6223919094b3384406e815b1c2a070c12f844d03d6051c7068e1101ba0764707807f03c238a40ad8e1505ee01840e188051006202484988892cd6153434a916f1c41051e0ad8e1506f6070c52c8147029a383c0ee8e51b0f638a252cc15b1c2a0dec17b81c301961fa4436906914b2097c70c90fd232129660ad8e1506f6070c0658e5114b2441c06f8e131c2e386494ec2c527650906120926581ba3842120c24102b6385413381c324ca388434b96d705ee387431b8270a513056c70a8267253a4a247145265a4ca388c041815b1c2a099c94e8e290482389c944c0770f6a1ee43f192891c3a077c0ed8e0d1c1e16d492e9696a4cb056c70a82670482132c70f8039211a0bcc70b86f326c542360ad8e1500c2070c846807f1c1e07640ed9264a6c715cca285109840a0ab2120c15b1c2a099c057929d1c521534710824122114a760ad8e15038607840f18e0d1ca23872932d0fb1c3945e61bd8e1c8483421c3f687e30172056c70a92650d2a204c11e82411c2e07b400991791c1a0dec70e81e31c2238a4c3d890ca2f3070c06680cb03b207847078e290a96388c23c86f3055a142c1e69178a4cb1f8c41380af02b638540e192651c3a45bc71481e11ca23832932c1df03b6078c7088e0d24ba38a4486854b0b625b64711516f815e02e40ad8e150386033430f854b1c4611e4b6c90fb03b2383c94793810dba385c0f997ee95d7038c70842718386077c0ed81e31c1a49749c48e288403077c0ed93631c19056e100815b1b660554575415b82b6080470880dd03b2383c0ef8e1d04e202fc065806f0f6a1ef4413884322de092c18081ed03ea385c70993bd051a3864157832aa2df0554100415b8402032c0628ced006e00e47098e1f03ea093412587690726056c92b46378d4e1eec03b4201840238447068db304e20374b3981f503fa384c70b803700de1ed43de87e3108618dc70e9265277a45ba31bc1c303b6525c92e8148840309c40668637040259ca31bc16d1c4e383457583731c2238842db97e50fd6221c31b8e290a9a) (q (ReplayFast.packedGroup 6 0x16c427d82ad1c2e469c34a871289f71b7433184fb30d611b471042718fa6090c70e86b51c2a041c707807f07be0df471588191c42133426884d51c3e38946d98e11038a09c4c1748198056041c084810b0fa6008c00780d119da1ad470a837d1c561a7494480d3048638740308e0f00fe0f7c3c887410f2a38a40e887d7111a2064711886b8dde4a7240cc46d0bc65a2427d47d38d6a38548bc854100c2041c707807f07be15842ad8e291c4607442f180bb119e189a1bcc26700ed090e35a8e1500c2041c707807f02120f7c07b80290816073c8bc88190fce090c2a0855f0ac2156c3eb8e211c52388c44685e3262e11b41e8915109f5090e40c87e722f2041c707840b0d6a38540858109005233b412186950d521a747108e2b06fa17941bc8e168bcb073c1ef80f7005607cc1e891a7102606042a488150bc2388c849850b0dba0a4a1bec00f04c2099c70c844b1b650de638290f6848720643f39179020e383c0e7840b0d6a3854085810901ee00ac0149289261a0de4711928f21ee3fdc70b85e104850de6015930d22f2041c70783df039e1ad470a80610212042c944881910d61f9c20580f7005233b43e990f71c2e1e3c1e8908323c21d040c0841f06fa0de432985e511da1fec22781ac8fa7018467686dd0f1e1d0437887d2a61b45e40838e0f00fe0f7c0e786b51c2a0184015810902164a243eb888d10321f9c20580f7005233b4714930d1c46178c98b83d11c2e43dc37886dd0e8213ec2368e210b9661aa986ce0f251e4a7628585050c1e180a947c0610dba1bcc3e9c7d31c2d4a2667692891c5215342a58e211c464566c3591592fe54a2667691911c424a242a48e22a3231724c354819a2f2041c70781cf0d6a3854030807f021604241ef8023001e33b43dd80bb0a8203448c88e29103215142a18e211c46172435496d89033042408587bb020e383c0e7807f07be1ad470a806122f202ec011800f0a8203448c88e291032102c0148ced1c4a44540788e191b66097cc218e210a92388c94486951026385c37990f6a5131c4c92ec6ef0f1e1d028c8c5470a9a389471080f3308638628bcc023001e034c11a80d10aaa38928a8c6dd1c2e43de1569321054d1ad60a890f68d5b1ab435a8740888b389407980f11c325c6c6d943df888a1c141ef82eb00520932882c02b0052492c35986ef06925034c3550f78052092a0a7d179029d11161ef82eb01ee00a4222855f0ac2156c7108e291c464414129837321ee38342de915122f33ff4b4f50f780520f7c175910504a633b4083810b072e0e5470e967521ed44163878444a1bb4754706444587be02e405682eb005600740118029001e33b40688445055a385c17682f51c3238742258db3049a1a5435286ab0d660c7c7158e211c261fcc4808e1b06e6574c1ca983504f6043c706800921ba383a222c2eb00460f7c015801d005233b4a718445049a247e355963e888b00ac011801d29c60f341ef82eb01ee00a40858593021e38342858e0f1c46111434a86b31c4243a448f982ea1d34c8480e83f2888b094c21d932329450f7e05682eb01ee00ac00e8023001e385417b82ef05e6387470c8e17220a38948c8844b1b6611141e694e307ce0f7c7079179276a384c3ca8713006e0964714879124ba164c2858e2321d2590498b525d8d2a02e40568ced0e821aa47108e4d213e388c2869032a2f3385417b8e1d305e38541798e170de6388c36e82f71c3a11141f38e0f079a0bbc70c800f05d646442258db31c2202e407b85e3262e1fc43fb87b9111a13ec80fc0092611111670a82ef1c32003c1759191089636cc17b8e1d0046384406891051c4a0bcc70b80b9015a00ac0148ced055a407c3788325088a0d24a06879522f21c14714810b30d63834b3f8e20a32338542ad8e230ac238a41798e1705ee387405c80b505d603dc014870b055a0f341f38e0f0bc64c5c3fb88d10c4d44160078555220945e63c886f10e8145662ad86ef251d446e2a388a33042456287ecdb32236386487e91599c56133488e8e1ea1fb08d487e917700ee384c133929b1c2943f62a382350f6a1efc46488a321fa159288dcdb30a8e08d488d8e1f099a38acb8d90ed3041446e88d8db2a23b08d486f87bf1146211423c855722b216c488dc547046a437c3da87bf1192228c49290fd8a1a17542f0862284e301742a3823504e1433e0e58fe0a13b1b6cb8f8e2aa0cb0bfc068832f08431584977441d9c22071c1b980d31c320c24007806d01ea107470d83871c3a61942269065084238ac43486a50f724a54c3a441d838e0dcc007827508a24274436841d219e18dc84c50cf838e03dc002925d307e433a87bc2f51c2d43260e9805f046a432487b87b50f7221f43f1814d213216c400a97e71c42151448197710d2a603a87bc23500e143260e98009000a00dc84c8e130fd64a6c443869512064c32862c26300ed3b0e70e81c91c2123563db91c509a2135c70e8e211c3e0bdc23488d51c2e07cc9be80f705fe235470b91c51c3a1eec40487b5104e003c8c893b3088e0abc70890c9051a07241e68e0f307e079246ac2f9253920f612f93a28d9f388470f8e11001e156417f844b1b66151411a86cf0d2a4722367c54500c608d48ec87951c2e387404081c905ea09c2357c8d1110e387c11a856b1c42018c2a2846922e2) (ReplayFast.packedGroup 6 0xa4c70a83df01ee0dec0a5823b0f4d052e0a58081060a385a0a5c24302963832149c309047238a413880b31c1e043c08682431c1a0f7c07b802919da38440e3891f0476108c12942718046003c069823501a2154c7124239847238641218e0d03aa01cc71085bd07be03dc17f9179110208ee0598e0f005600a404080831c2e08ec71142418de6500211ccaeb0166383c0158029047202040418e171c460c1411dc55b0de60ab40c8850a8473090c70683df03aa01cc71085bd01ee22020c0c8852daa12f2059c181016638541218e0d039a01fc0398e2107be03dc011800f05fe45e411c80d101e638942a28db70f4e08ec7144239848638340e6807f00e6388402f83df0a82156c2b087d71c4638a4443846d0b7a12d20c0ce1915d6090c70681cd07be01fc02f82390fae23440598e1503020dec70e87951c5201cc71082431c1a16f40e686288473090c70680b31c2a06041bd8238830338640c080b31c2a01cc71082431c1a090470e8271222636cc4848e1084e338641208e1d15d6090c70681cd00fe01cc71083df01ee6014855424183022bac0598e15048201cc71082431c1a008c00785410a8a034471280f11b664dbc708418195d602cc70a82431c1a07340398e2107be03dc01580cf06160c1470e8e1706f60f441388241030215242f08e230e1a142a146d0f51c4502ce01480b3051a2bac9ce8e18851b02cc1498029051a0902149c0731c42090c70680230052003c2a0854d0a8a38a47128309222a094c06880f1083a36ca059c0731c4200a405983070526092c1b995f10481108e1b987a685271a540398e210486383407b80230052003c069823515d603447128e190aa6153c85f8e291c460dcc8ea40b3816661e2120c2431c1a01fc0e6814b81ee0f7c3d340b39c3a01cc71082431c1a008c007830922f202cc2a0854501a2389422280f301e238443da8e190fc644c41b98fc28167090c039830922f21a5470681cd00fe388402f83df0faa1f5c4368887052612dc2368e2323c2108c70b83cd0de64fb2039c2431c1a10643548e150ad636cc0598241048638340a5837b1c3a0f7c05986950d5e15ac6d986b506e6003c1bb8e1b0fa6386422c890f1c4a08d48d38e172492383c03f80728fa715ac6d986af01661a541ef8aeb04be467403946b585fa0c0c70c8e1715d6097c8d346a98d6602ca2b5c14b06e6090c70680290ad61aa470e456b8166008c00784c50ad51abe357823984723872357c14b06e6090c70680290d530dec70a85e58612092a11cc2391b661504011800f0ad701ec18580d08483099c3518e2a84770decc014239848601b40b540b38486383407b802b047213242d882411c4a134c6d9823b016e02bc0a49073016508ee0158239048238942698db30996387c01c824309a238ac26485b11c1a03dc011800f0ad638a40ea814904761a9c06980df0f76034470c807505f6099c70a456b8482389411c814b04863834011800f0ad638648b980f31c3a44041bd8e148ad7090471284d31b66090c7068aeb047610660e38e108483090c70682411c52106427dc1d33005106601582390992090c20c8db3046a16c470683df01ee052411d92690d4e388c3dd85e521be01dc70a8e1f04ce198a20cc02b047213242d882431c1a03dc2678e111c3e071c0a487eb211a228c4688e190ad62112120c5630c3e193a11dc02b047213242d882431c1a0f7c07b814909f6220211cc2431c1a0f7c07b85410aba155c2a88e291c4638940ea8083046a22041218e0d0aba39420a5c14b0aba38a41218e0d0a8207542a88e25046a03dc1ef85571c46020c3d3414b82961a9c3dd82411b6608ec70a84191c322bac86f971b0471198e2668e2a8167132c05945e5848600a467685471c52492c882834930325d4c088441980520bec20c423b848236cc0a586a70f761fa483483df0cc608ec70c80af0bc909060a587eb1146134c2678e111c4a387c71388450d5e423470c423b87be08ec13382411c5508ee11d806e8cc7097c41e823b800e08ea0a5c2431c1a00ac6768663039a383c086810f2342090c70680f70b62052a331c2431c1a03dc84c462b84ce423a2f2c2ff048638341ef80f70046003c068844b01a636cc70881c721321e9c27dc6a7000643ca20cc6b304990a4e014986c851b0dcc12742718fea21b441687f1215e07cc1bd828d04760c4c20c424387be03dc0158ced020e04240858e0f00fe090c13882ff06160c141848e191c3a385c70a8aeb07a201842f282931c42464471491591c464c5c2a590848527090c17f8e190612385427d81071c1e0c2c70e83051c2e0f44575827107be0a4c88383751c3605946d980771c221ed4226886689f7097c12e98011b650a4e12183091c2a01840838e0f061638741828e1707a207cc17f8e1915d609c4067807f07be03dc0158815215e424c3f790a5052606042a486dd09f5179612183091c2a0c1470b81f305fe3864575830b1c3a033c0838e0f021604241ef8ced0d2a1aa434e8e211c5609842f2881b047913ee2f0850b1c4508e611c8e2a84e3090c06081071c1e008c0e881cf302638a2121c2710046003c3e980d101a6090c70e86b51c2a01840838e0f00fe042c08483df01ee00ac0148ced0f221e543a08e2903a221ac711854b0bc602ec3eb87e7119e223498b862b079a))))) (q (q (q (ReplayFast.packedGroup 6 0x34470f82eb06120c1418584691c2a385c70e8261010207cc40981c91c4e419c40e9853110e383425c85b10d69039e00883270d2a1b7c71084511c56019400785450e321f5418480d10ab60f3c711889d08da5eea008c3270d2a1b7c71084511c563844032807319da030407780f11c3238942a2837d1c2a1ac4008826d04ee384c70d804913be07d41c1984f005e247c92b846708fe387c25b8e232146039a008c32706fa385435886ab08a238ac0778e1901e2389438c86df1c42151434a8e11001e33b40088e0d3042227445090a3108612ec49085b12be63872008c37d1c2a114471580ef1c3203c471287190dbe38842a280d3064e1a540318e1100ca01cc0e39821113a228444c90a3108612dc35484bb124200442368e1f1c3a2224711804b30d2585a1bec6df1c4211441be8e2a864f1b7c71084511c560c9c70a86cf06fb030406180ef01e20df470c86af1c491b3e36f8e2108a238ac1938e150d2e3844032800f0d9e1f5470c814b05fe18fc71280d11c4615142b0846d1c5212dc7f189228fab385436f8065001e1f540688555046638923eac4511c56098436f8e210d2e3844182830b1c2e3874409900512411b3e36f8e2108a238ac1938e150d2e3844032800f0fa6386438c82611c4a155426c80d11c3e0c141858e171c3a11347138afb30a61b3c23147d38dbe38847088065001e052c17f863f065e38940688e23088e08d42a2856108da38a425b81cb2df6220a193c4511c563844032800f06125b4494f95df252a613c70b8e130fa603442aa8e25299a0c9c38c9876864f38442aa8e250ac238a411a854101021b7c71080630ad23f8444f82ed101238640f58447064d1f4e04086df1c42018c2288e2b01a603bc0788e191c4a0bb4158826d0a8a55823d3d8451c191b7e03d908d1c32157c2288e2b1c22019400780d105d60c24182830b1c2a385c70e826103e61b7c34a823d215e20fc490871930a11b7e708830b1c3a07241828e170102423470c84511c560c2470a826100c20bac57584d31c4a1c64490883f107642bc44491070a86151c1bd8e231c525e2470646cf82ca383235ac81702bd1abe17785450d2e608444e90a3215e459a228c6af0d6a3864b8184511c1a13747128e11046a389c0adc545038e16dc0ad80112bb51ad626e8e251c22003c846863f1c42601c711463f8ab618fa228c4dd0c9e137471284d51c423844c038e230d6a114470c84db0d9d1ad6708800f0396071471498411c1d114622886af89aa3882228c45109b6387a228ce11300e388c2a280632e0608d40b28e1b08a21abc0f58e151006097444496d701021a54c2b46afae06384471398071c4611a42a28063046a11440ad8e0d0d5e384c13486a52da24a7cc2790611c2d056e0e385b702b51abe0398065009207d4017847f19da4e8435293d28d53151489e43cf9c2215142ad8e23300e608471542339c4238541778063046a15042ad85611c4638a4041846d30964294851982b096908062ad8e230ac238a4236808303da018c11a854100e6003c11981f503fa384c70b82ed0562612c10087d5214a4a5c38c882d2146493c25a84b70dbe5fb42dd85b90b7a442c70683cf1fe9198e0ea81d7302917062af856b001e4bfa2b5d3dd2536384c01b8e1101e6389402e80d30182613c27d8e1b04de01bc3dc824d253e613470b97710b82605227dc37307160e1c70690c91c3912f606092951c261ef442187b5104e12f470e856b1c1a0e2c27d456b8f6a209c25e8e1d01824a5470987bd10861f8c0618ced03a613ec1b9838d070605342d885b7303913ee7d98e17277a384225ec0c1252a384c069800f070e094c7d981ed225e385a22dc03726123842222c25f15d6448a211d8210cc510763df825f05de2bacb6c911b1c521724c0183d19c1a074c87d42938cba1a42121c29301e236cc1218e191c560f4420e8e1504be38445758e2700ee1eec40484d109ae388470f83df1c3a1e54714916f0396466a20ec0c10d4a09441c5841d1c190a4e71582431c320a4c26e8db31c222bac2aa800f00ee1eec404842326e60342211caeb061638741efc1c922ad0a4e2aa800f0526385412f90771b650f4671584dd02e50a4e18492fe848738ac12186a31c421a9470a84dd1b661a5426b8e1f00720a4c70d91c51c22387406e930905ee1ed446a90871dfa384a149c00f27923834033814a84870bfc0798e2b0aaa003c8df92ff1c2a090c70d845b238a384470e832b03920bdc37d84dd09ae36cc70f80dd007201c446a8e1305ce09643e6806721f5090e1d2824304e301949c64243801e052a11dc1cb251908e6007806b029638642a58e23015e132c70f803900de1eec40487b5016e15b470894510dba1bcc0f58e17088e11348a18e1c829703cc83d40b39c2236cc059814b1c32600c05780b9016e01a470a90751c36031c05e8ced06f64654709832b270a0b5c7ee40b3801e5c3c059414b80d2052c70a40b39c2236cc70c80b30a82003c068814b1c2a1e5420e8e1d089a36cc05980af01723f0c4ef8e2b1c261a948728fb33051052e9b7980281670c241858e1526de3872039cced005601cc71080b31c1e0434087814b0a8215342a48e291c4617f492e850a829708e4714814b15d609c417f8e188297090c70682391c5213ec0a58e1d047260ba0a5c2431c1a) (q (ReplayFast.packedGroup 6 0x8cc07a414f81ce386417780111b66097c0598e2100e6003c0af907d000a034c3d040e781663884039800f02be001406980111b66039c70e83950712385470d826300ee1ed43ca983c81cf001470880b31c4201cc007815f20fa0dcc06980111b6601740e480e71c2a0bdc8ca8e13029e1a5434b8e2b0302387c8b190df1c461ee48ec905e83031a1c9a5909c829f001406980111b660bdc8ca8e131c22072402e91c90c56387c715939b096e385a073c0111b6601cc007815f071660ec70d40b380e6003c0af907d06e6001406980c3002236cc67680b31c4a03cc70881731c320e2c1c4838f070a385470e952504be0bbc0e48695211d02ce039800f02be41f41b9800501a6030c0088db319da02cc70c8e1102e613ec1c4838f070a385470e952505ee072434a86a30c5638aa059c0110ac6001418680f4800b02cc710855f0166388412180051c1a074c70e806b030100160a780b31c4201ac07380051c2a00446d9825f00e6003c0af8373051a1ed48439107112e385a146c0111b66039c00282539c2a097c5758076829f02cc71084c704a6387412180b31c4201ac0a78e0d030307547f98e28829f16c40c08e25029e02cc71080051c2a039c57580111b66172471490fd088a388c44e8565084649ea129c243016638840e981d70f4d090e1298e17029e02cc710806b01ce001470a82ef002236cc575805d001e090c85280831c46155c44b4253829e039c0028e1505de00446d98aeb00ba02048528243802236cc0738005088a3852100c039304506060a780b31c4201ac07380051c2a0bbc0088db315d601740078551048603441828e170102060485287b9239e61ba0c0c0b31c4201ac2a8800f01a20c2c761414f830238a407380051c2a0bbc57580111b66097c0a783d11c3a02cc710806b1fe5060607380051c2a0bbc57580111b66097c0a783d11c3a02cc710806b001e151c2a58e251c460c2c84b414f816e02cc71080111b66039c0028e1515d601cc007907d02be172471485471c4a44b42228e1d100e455c70840b380e6003c0a780b7016606042d8907d02bd053e0028e15029e389411980e705de00446d9825f15d61e820c0c0b300ce06042a482011c4506060a78e2501ce001470a82ef002236cc12f8aeb030208ce34b82428403053c712800f212e053c71280e7000a38540088db304be090c18286971c2e204c40e9087110e1ed425c8009107902ce0a78e2501ce001470a82ef002236cc12f8aeb1c1a080434a87a10a9a02cc7144201829e389407380051c2a0bbc0088db304be2bac12186970f4a388c8ec84511c2d053e25880e7000a385417780111b66097c575800f046615140a78e17060a03440338e0d0832249c10042358be60652100c05d21c5053e0028e15010215140088db301ce0bbc12f8aeb00ba60248714005861200147128069001e42d2002c06901ce2bac0088db300ba003c11a8e2b04f21c640688541051a157c71082010ac2156c1298e291c460dcc3318083000a38341c583951c360c8470e40058b7a053cb4f8005079d0a36715828d098a3882146c695002236cc0738aeb0ab6388c87a88870f7e5c6a11ac6a5046a388407380111b66003c94a8e1304d6093410092fe846b003c2af92fe81cf3864073806b001e08d417f80d0846b38642af80e781ce090c1468e2106f2003c71285c11c461b3c70b87cd2202385435780671c1a00446d990f5110e1efc11a84190f520bdc70e8459218a386a367ce2106f200446d98e250b82388c3678e1505e660243d446cf851a003c88045c19c4a1704adc46af85f20cba2e0c28d001e440470a8e210a8a08d41bc80111b66017417f80d1004a019c70685c11c2e1bcc156842b117638722e0c545002236cc11a805d05e61e841318e1b08b23874761837b096f5dc4857930e86fb0be4c38428d9c4256e41bc80e7002236cc2238e11048638942b0828d1c52220c404977a851b00446d982430ab60a347124379ab7245fc0738e2b001e0c8c1218e2506f23884035837d24da38a21bec4cd1c3e004488e8db286f3039c1bc8e150486389411a8695002236cc2a28a4d1c520df470b91d9058a388c7098259006e01bc3da887d30590df671480111b66017404082f314b1085e12c81ef006e608c10b88110f790de634a800f27ba01a483240e7802236cc00780e70d2a0de425b8e1500d24a6c70985c11c42052c1be45c185f600442e08db2896f039c00786971c420b8e17f82e281cf00446d980e700d23854133896301ce01ac03480670d724f3c25b86af0ed20e7c22c9338847f08fc35ac03720e11abe0738069002236cc70a826700ce3834357894d1c351abe07384b7018e116419744b7802236cc0348e1504ce019c9328e1d05ee0f42228c3a110250f3e44387bf30450e0e828824c86fb6174712432780226042073c0111b66003c0a582ff1c4a034411a855f0ab6388471190f5110e1efc19383791c9a00dc709929b01ce38521bcc0111b66099c1398e152536384a193c00f029638940088db30ab6388c2af8e2121ea221c3df85611c5208d40738e150d6201c40088db300e633b40028039006e387c709890103ea495c1b9839321b9039e00883791b65004619386950022039c3e98e1881cf004419386950dbe38842288e2b1c220194039800f15d6039c712855509b2) (ReplayFast.packedGroup 6 0xfd4a72504180a6410286fc0d72f7943760e6971084730b5411c50db8c2a1942864c2b32e29431601b8273304508d60ed92668367077408081b30469115e22b878c9fef17f47fb50c1860a1bcc8fb50b58c4e232440150ad8e6e4f1a855c6150dfa15cc24e853484a30c1c12850658caa1af42eb90649fa31c047e8509d8ec61e5ca4285cd086654b21bfc75506fd426618489dea0cb419480a5093906a0b0a848c4e9228a139a847c4011bb916ae09b84a30b5542361238206a10b4d2c0af50838c264d2c83ed6f322da16a283dc617080248ec74a50778922169a83ad41d21d141ce2bf90390bd241c60899546a0df489cb7889648eb71d6c9114bb98e02283a5dbc6550d312e4e5db8bb9176e1d643ce922317252ee63cc8bb8a0d3184c32550678e8e48c2832d1db115541863ca8460834f04740d3505f8ca213640b550538cee4b0c7874ad9a812518c56c83b9172540168028b9517760ebc5bb5005a00a2f441da8bf2a00b0e9c1d58c60a0031c2c0684ff58e1603443208ea29fc7082c1078bae9fc318642d34fc3a3d23bc27bac6c32a713c3e19b83589e17522c9384f098422522c4e24efd84221afc761d4b306b50e0e1ce839f060e0e0a73bc3690e721dea728c4f50e461b82715c17b2dd938a632a87a8916322c480a4e27867a5452149c6f70525389619c89069c47575c82995de9c4300fc24496e5011d387e10988d9208a5dd433b4e1d863e1cec8f248818c3607040dc83fb2c6d21b6440886c9c37121c70a4e19838e079a70bc6550ea61caa70ac33726c1384e3a2939f25f10a3632e831f0dfa0a4c97581f7009e0b341464e118d4a5b42707c49d2e6d383635e92189bcb064c0cc81dd0c0137761df845e9bb70f1496640af8bb222cc45b887d100e12d405b80af03cd37662a685b3096a5e9c2ec4db78ec21e5a6d9d0cd0f2d33b62ea8fd909c12bae13591b094b35a6c8569308949b5b748379148940b03ec3ed49e18a9649ca4e8c1bf009a06f24a6c28729d1249e1fc829d2f6e56cca2647b186fe1ec434c490f875219e246ac97904420e4a468c101032922ee026946891430134052488d8b2616447eb48858dea0b9c2ad931c91033794132933a90db379499d826304ae37aa435c72d1ba9219e0168845860a0a9233cc2110cf20d6a41dc66b063d20b6416883b1bba0964787483b84d609546ed482d9e16376412f8f0890370f9c2fd4819805200741154817aa7a19da408c9790d1d1fd637d829d07f20b9a3f8c8d9208a4bdc33b47e9844a005a3ead47124821094083929f07451f4e20195e706dd1f4634786930e7a1e241b747a9890e19d23d3c4a9272d1e961fe920a8f43196c36a95048dbf101c0de4679a58619e2367c68d0f12464a357c33d077a412a331c21125ad18ae26393288c53100c90845f3886246222e2d01d2ec117069b483ea8ad7153c2908506829f053c73f8e61056239da28bc78908b913ee2b98fe8897b0fd422f44bb823a274225bc78b08bd116e1a2963288931cdc39f839c888b1d149a8442388020fd40c9441d89ea145cb96400f80d2003a20cc5832e9504a62018343025248421e8c2b9224a0d4a1e7c7492cbd0e5e24d8e4e87271bfc348438f8e6a1cdc4f04385880a28121bcc6f705464b7c8c0432d81fa436a193c5d728a50c8637d829d0de90c7e27f9182851b028c06080ed20320a9a129c0ed0145090e39e8735073508e6075804f014e428430e9021218108ce08096ac83fb06948484181880211820a7c14f1eea0ad479b414f856e0acc79440e785fe0cb2059c0e5231901ce1fe96b680231ccc3c64005800a00440b54017867e5b1a007c1f524ad00160078159002e003c00280111b6601cc70a856b0ece039a039c005002e003c0398e210b924ee2039c07310fa001400b80f31c4a003c2d880d3002236cc2a2969f0976388c34a91d91c2e0bcc05940e780e621f40028017001e16c406080111b6633b42b589010d2a384c98c90bf0b8a07b471091c7097501ce0078005002236cc00b80e71c2a15ac3b387b501a602f40398ced08b6437c7098e1f120207d41c9925681cf1ed4002801701e6389400785b101a600446d980e704ce09647158e1321be387c9cd8e17099a0bcc7108545016760243e84017802236cc70c80b31c2a097c00b87b501cf00140698326802f003c00b8e210b9238a40088db31c3202cc70a825f000a034c222889d01ce38942a385650846608493d8e1f1c56388c10086a30839039e464800f002e38842e48e291c3202cc70a80111b66097c2d88005018238440e582390c51005e70c80b31c2a0bbc0088db304be003c2d880e70f6a21f4843814f046608f400b84b8829f004407a800481cf00446d98e1904a602ce0078005018233b40ac80b31c4217142e593188167003c0ac8e19000a034c06080111b6602cc3da96fd303d02ce00781591c3216c400280d3018200446d9887d0166277c07a969f1c4e384c711826b2dfa12f434a93c31c3e5bc418f86f31c2d02ce0088172801f001406980c1017a00446d98073001e33b40af907d016638840738e19029e38541ca838b072e0e4c70e8e1b05e2112413a96cb0f6a1ef48008843063a060470981f524ae387c8e4869525290606157844905e20dcc00280c10562385c0fe82a5079a106a0a7c0e7016638840028011029e))) (q (ReplayFast.packedGroup 6 0x1e744d650659fce378e34c89db939a55ca4ebc06700ca05c24e7c1cb03cd27363cd8698936709746f146999366276c34c8fe693671e644eb49a1aeb60cfca044983890e41924a8c6130c911a664eb94cd139e2544361879913b6254434c895713991a66a6689cf0caa19bc1d2879913b60f1c4c19349138a235c47088d310a21a6485b89a1266226caa66c799209a276aa5ec5d7202952ce1358df4a92f0a8c1f840118df60044513548b8b0a3eea919c74107d25c2a2d5c73d0e721cfca8d86b684e304e41e2827124661cfc1e283fd291616aa9e3c6f5060a5c2a2d5c5ab2d9212449e3548b868248caa39d29f13a551a636c87789d5b186c2d745a38e8e572c2d190409d1f19840fa868c9c8f391c7474e559caa068c0d08eac9cab00140cf8e549c8f391c0d2819f1c61518e30586130b29517e3c28464857720e415d542581160012a08c07d01063902a06c5f90ab25812a05cc550f3a3302a04c3f907d5500e3b585d31dd61cfc35853cf89ea502a983cb0518f61b2463850c386260c6c5b640918a8614442b290c30121410e040807d010639ca4efcfb70b591ac6a87964a871b0e343588c4307622bd2358c3af075a2c521c6cae117c20ee45e34123824607d402493d70d6205840b289df071a4c1a4efc16502c207d4024806527a60544b38897913bd1ac6358939c93bf410cb7146b183ea048c9eb930700f6019418489df0d624f3c359830909be155422180d0871b0e3419e85e4a7db16646ec53d783ea1a94aef53cf867a0ef41ce4c2f8b0230ba246c599008212329e4c19d26a54f1e7db96c2a76f1d042c993b6a77b20a42c69424a76f1644017440d97e631842068c20a74b4e949db8a6d07622a2a9dbc3ad077229d29d2ca4514a20ebc5235307809208b432d96e2a4ab11fc92a50998f361e64614438da76a0dac3c492ce85a71c0427d412383ea577c9d284db03ea01240329099260e127496f93b7044e0b4c52b8123071a048c36fc6170dbd4e5e534932394a20ecc54547f3ab762eea355d62d18550b4e02481f500ca426498386ab2fd24e5c032804903ea426498384932bc24b7c9d282d3271a05b2169c1f500ca4c1c96f93bd21324e9402493b7044e092434481670fe64c8c16982e4a6471c1499153bd89b21e2c32853b7877a04940b6530780ca012484c86ab0ed25fa40fa9119045a59c42018361077a4c1a9d2c1f5009201940b093a50bc94ed60fa9119045a100c1b553a5ace2054496f53a18c2e06f29cec1f52bbd4e6e5948ac7062e2c021c6d7e903ea59c40b686830d12482c96f838d2b8949161ff84609203314cac48c6085a72404077924505a60bec9db83bf02da5c9c22f539789264b7c08795d2a71b041409292530459410e82187890d154e260828ef09ee7182c7b953858b463fc29c0c659257d4c3677897d90d21468610894731c2d3b9e42c849b0ae646842c3918f09c11dee3af877a9d9314c48f14ec78ab60c82762d1432c824c3231bc6370291073e0e781cd038e074c77341cf9d8a07140e78ec89d8b3b1c762537d80de3ba401a8004a1ff0fe414e90fe8b8317041f953738ab65a2a870c07f21c14dbe2a180e5047644e29b4c1db07ca5f0a9b1c6690cd6049a86ad0d50eed45063a39140a6c310ac9a8c3f507d5012e02584aea673162c2e853178372070430896189ffb3ff486e530d806a4e92983c74106d6041492b52ff81020bb485252fb96a22e6463d8c6f18e6084c70651039b82440cb4f52f98856060240bc313041e205a78cc5fb275a3c642d452f78b0205ec728529d880e0ffc94e8a8aa5d708443648e14a59b1d943178796a53b1e7455b529bae961cec8f7504982f642ec423884f10b61ffc85c844f20914a3e95690389d572e3452f817b16f52176908885d1d554a360ee8196a51756f485d502b82b205b481580290b1e040c414960aa5135784017866b25f549ee36a9290a4ef127414952738c6a49da936c40d24b949a60158021028540ae0ac816d2d9a011c0a141a782f6598481581a6a4cf58d4a83526589a25f3292ec17b0afe4222904d209100d4226b5996ec8893112418390ac977f57848444b6f96de29ac08e8bbea4971e2c952523b81c60c74b8b81eaa4131f9486e50898ed6422490445838b0648ba90cc17b08165ffa908c40d2dd9051e0e981468cdb5f0c33681928cc70cdc331520b8e7a0d24a8351e1876a517a8eecc0714f604745c151db82a63baa8eac691099a1a328e7c1db1b650bd617b82f51e95471e8198600a363314c3cd8cc0a34f0424c334de59bca181a2dfc5810b7d049e0938137005d437e0e290dea0df183483751a18c2a50423eac3490fa944ce0e2913294b300e452c415b81ca056a8cec0e52fc53b961fc8ee49d570eb4755519581025d128c8c0df2e3543f601490fca31b1004a0151818c2e3dca879c25f21e537062a48dc0a2f3143cc2d516f8af2193a435c61510d5459e2a29170a2c71accc2c40e781e6039a8acc6192ab93ba60198ee8a2a316ccb525143833e5a7289ec0692d4144c61df96bea25f185498349658c1a2592892c6f72301448e03e96eaa0c70764831511d81da5e2a88dc6130b5d444e21e965ca20f0194b33510587f658c2880c3492be943f600e9602a1f7185cb1750f3861a4a2a872c0df23b909de13b95b6912f1bd42af8896a1c7) (q (ReplayFast.packedGroup 6 0x6c7ef4a2980363f5a068c01b01a1288e00d8fbc805f006c0174a1f80363eda50bc01b1f7123ce47988e4942710ec8c44a09878e3f9a1e7c701079d281e3178a1a8c0b18bcb6995a50c092806456859c93fb10c484749f98caa1d4cab849f3a35218124f8d2152b2527a600d87610e1e3a8a4f2c17b10b9276e141903a93af032c05f832b22610aee15d92ba939b4aa43cb49c18e02028417342bb857623821e9c65709ea15fc24393cf28a64b2445583d323d926f600d845f086a5eaa4d7c4f5090e4b9a4d6c0292a5d26a60bd808b035526763859604932f1d4c32a914c80230fe40084969853a52a4190495f895a4c2c2d6495581564b6c02782929293084c9f146ef8c1e13fc18f97070c091806305862f0e761bbc30049418e8224f600d912a9257183c894490fa9aa1cdc30592af0c011bb631e85d0870f0e1c18045cb892a3f82279c3e7032d0a2e2e58769099104ee00d813b2bd505de23484888193088437f95ec818f0f141fe845e818b1be430a91fc817b100423240898a8a4722034c95f06dd019e09f83850e7e5cca032c25519ad016e02d836e804f3adc6e482591d65006e00d83a513ad009604582c2803749cc013801b0f32281c03486130e8e1e6401280c7017a019c032932727ee05ac4879069135a27940898133132e187c31791bb127a4fec50988470b021eb42f4972d02f628cc4de83f508564bf437683ee80d3009c00d879924e6281c01280c500ce01944fc932702d64f044d68113078a16749fc8996804f3f9c1e4802480471afc99f401b803649cc504401b804e28bc01280230c3e18bc50b858100d2006c20086170ca215cc4f49381146e4c049938113026225a44d7899d066a4684511806b8e8a1bdc3c6401b804a4c9c00d40698c5e285c2c0861f0b6228bc01280c500ca1d1c309920504e24c9c77393c1022626744b489af13d20cd49c091a1146e288c25086f705263ffc9bf878c80b71cfc9dd4023804a4bbc91b9069003716c401280c500ca008c00d93011e9a4f02013c06b00ca1c1451b92731412009c27386d51446016c32489511351016e032806b09ce1ae4270848525ea235c3d692731412187c3178a172e5a436c4f440278e0a28dc51e80270daa288c32b84d712aa1ae42b989e90ac61d84012805b090e27f4917911b244e15ec0898a171e12267495f813f0c3e2504a6a92f71381016e32b892b004a016c4a4867525de48dc3cb94d511ae237c46c89af1282102c4e0885b112a23fc97394432dda147438e84ef09e60bb41458087011205da013c0270e0a03242b9850513d2158c51b8761004a01ac034806700ca1adc99584e50e76194c77595a3090a28243098949246e5354300894113824bdc50b49c78c1a484a4d4c6152b4d269612c8ed4931b377c0d28dba9313421c3da883c92e7151425a49678bc2140a4b1c5e102fd257e39f85ac92b31bfc8cf49558dae25a24a4c61f0c5e107450b4945837a48340dc477d8db6380234cd46b06a9009683280250786378a012c6990f3600944a2877d12ae27f23bec025266241944a486d50db228bc1e589f312a900963be90650d32006c012822d078e276a4a4c06b00ca4b423bec77d128a031c05e832f129201ac03480651c024b444ac49498efa251483286990db20f2c48789488efb251483280c7017a01a4032832f0efa1ae4700895912ce257c48786bb079641344b1477d8d321e6c3be490f80ce019409c816a8efb41944a2877d12e60194033816b02720f2c9a3904d02264cc434c8989121e1214917857b0f3a259c503899714520cd48d0490f8efa41944a28973121e262634c879d143d243e832806500ce05ac09c83cb209a044c99886990f3a243a4b9c06700ca008c00d950513f9243e4b3899714521954487495d866a4b524aad065078e26a4a838a0892931e744fc477d8efa25148328069139a25549c8895d1bc641344a4898912e625644d2820b1e3525761e38131080a25724aac9cd128a41942038955078e04c44aec36f13fa1cfc4dd4955939a1df44a280c7017a01a44a4898913fa255c826832f12b227c44d293449293019c0328954910322044dd477d928a019c032877d12922556099816a9293271c4b9477d880e251434c877d02620dbc39f89bb12b20c6c4fc477da0ca25544a4877d209a0f2a3bec9452662419434c83cb0efa1e744fc89971452531c4dd83350eaa1954242857b20d5255683289570795252634c8a1f0636257a4a2c6990f3625744d4830d2a2a4cc483283a50d3201a40338065003600944c686b914021d0c36b86d902d608b40898945132e259c514833527fa20b43aa8237108e1134a324945862e0c6c4a48963128a257c9fe8ee10caa21344aa88dd0f5128064ae93491353419434c83c7147a0c6c4b4498da6be55d24aed50f12ba4cc483280c7017a01ac0348067065e26341e5904d1352280411b8ed50b6e3d4a500d4090d3126a60348065003600946ff8f5504b2099c79a934f1f19263634c879b20ca0f1caba495d939a49cc83280c7017a28241e3832f26be26344ae80690036009436b86d9135228041169344aa2b1a643cd859720ca019c032802300365414aba550f8d321e744b35507818e02f4035806900ce25a419782371daa3d4c2db8f54aa0b0f1ca66c14302d550263ce8a28a6930f2c83253318d32) (ReplayFast.packedGroup 6 0x4ca2af8c6b90cb658b29c4d3892be2598a16dc6ff0e8a12747e482db05a559ce317916e96172c2c3628c8aacc71a041ca876507a61d1435c93892ce61e5c31796750dfe58d48ba95f52bbe598ab3ad1e920ae089c2ca81faace70e5435c802100ae012489d56719fe64912b25c10b0739578e1df839aa7130f4c32d8681072a1d943a286b92c96015c24995e7220a558438894e528c64e24af1564b87a6196c35c966b0d1558c6027805303811a06b3886812be310c4b2e53258c72192a340d6710d720f4c9e687650e8a58c425284931ea657c43408eaf1c461d04182830902164c946f155f187a659c4b1884a50d721a34af8965cac631ae49e687650d1e1cf47118eaf2c960c24b18567187a61ae4948966b8f0e5582452c59b114a1e643d68ba517325cb45d4566787fe3772b31c1510745594eb5a965ca9cf539cb294e238eca388c757565f94861b345334e2386120e8a1cac3951c4659763cd963fac7e1b343628c589c4710c471143958d720e528dcc63d2371408630b9020acb32e645c984f517512c2e58586c11619595658685d7162558ce232845f0c9628dc32855d38246012425087450d72574cb19838f0f0e52e490390ad82c242b2b29cad70d822b6ab25c6b900f2054440854038d1e1a4c39d9402ac7f58fc57f56498dfe4682b20c0cb017e0caaae9c6b92ba558fe3608afaac671ae437f82232ba7574c34556318d1e1cf432f937922750bee12682fb05c158be17d93b2ac5b0ef43675617943e582e09393baac071d1432e95d8abeb1ae46f189790d1557ce25094c6abe30efcae955eb82ce44ea0aac15508720e62ae9c6b92ba605444bc55e7899e048c99455e1ab9605ba914c6b92451574e39e95d2abb712b44bc55d7abbe0e8aae9c735073e0e74747960898a3313c6188c3d18a2309c622857d27014c2e3b284432615571696d964709d156fe09184e4ab7302ac07a55b78c161e32a99c4f502f654caa4cd49915a908ae01680210455569e94f929505c1569600e80a6a9871004a614e23877e388aad1d3af0ab2181aacbc9d1014e5c32306c02d0549181e2c2860d1bca0404303458d8b1a012aac9c05103811716a389241283a1712abac5fb0e81405624290148d5b13042ca86ac903320642ca4437886e10e4068414187360e7c21b918a825b050409644a98c32161c50f8127095216baab9c2e1279e0b92a9fc6b30b9d54260f180d087a70f4c2f9957287a71db4b8f953f0d961b1c589871f2ae61b2c36383bf097a54249fb950f15da2c0c58b9575161a175c1e995898e0a2c92abac6132ac155ce3b6953f0d8e55c63cd8900aac31c44a8d555f82020662aaec79b1881507e1a28425283e51c2aa3c79b1729508e3cd8a88910304cc440522182ba48821cac4c7231218d4a1185cf072a58e27cdcf9b217504b6096802eaa7f5414a9ec3bf2a5f54246ee952d8f16546e9a39515944619424c3c60b130d12f621284bcaa1f182c328864b0c62288aa84c42d05fe118aa83c3492c9154163cc879b18a553ae31d8a22a9cb185cab494e3a68e288aa54c2472c7151ae2b09114a8cb1c4438780d09bbb10c46ee544388fa58e2217c42f01a15106201833d2cde0ef4a04ca2f06d1500e3c385a6a7f73ee483253f98afe554485d53398c5a4ce21e7c615079d41ee83d92368e131c1c38480d0a7c70ce49a4c28726914f3e027822ca1d30d140f081dd21d20e8a9ded41d07454ede21583f50eca4bbcbac9240a75723047e253a992261dda9c8c28727fd1c8e0bd85810e454dfe3179068a6c70cd4706534f8e8e5a1a9a4c4f50b0205eca2085eca68f18ec32552df87f64b7a391c72325694d1621883bf0296118a99fd0bb0b023e6e0bd95089f27121408985ae9f23235c471953e8b5b16040bd861f206d01a620185ad00d216242c3821f043200ba742c1851fe5190e32180d09d071c440684e819d0a3a0c288850f1d013a0e7c885151d053a167428f9b0a263e4a998c0cb265703343895327ac32066c985c63b0f2d4c060cd970ca517044c9454f4d8c7218ec2198f4ca5cf18ec7f952df8266186c0e08651222e3ab24e0c40713814b4617082e701d60cba87dc61b21f626ec0998ead0ca2192c028852d0bf625123eac90f0eca51c497787d50c760652964c19511a2206400b52a9878a537a944ca11032a0d345065273a46e55a431d8a32921f18bc487526781d602a292bc6550116205a2d1c3a52d9d006e00d85a293bf006c4ef49478036251a910c01b2805484e00d9654a417006c9db46b180361ac28f6c01b277946ee00d9362a353006c944504180364102093c01b024d438e00d90e2977f006c5df48978036225a8d0c01b24cd45d600d920aa003006c8004235803608d283dc01b20f53fd600d8ff486f3006c1bc4811803620423e9c01b0fa5223600d888c91ab006c46a517380364ea2898c01b2abd384e00d8e12a12f006c84b512b8036495a0a5c01b0295445600d97a0a20b006cae94979803625e2751c01b1d45419600d94ea9fe7006cb2c4fe18036594a7efc01b2cc53f5e00d91049f7b006cacb4e278036389a7dcc01b22e93ede00d95e69ea7006caf04f4d803656fa2b6c01b0ad93b9e00d94e29dab006ca724eb780364eaa6f1c01b25bd1f3600d87cc9b93006c9104a3d80363fca51bc01b22e528ce00d9114945f)))) (q (q (ReplayFast.packedGroup 6 0x3eda792c43f087a0342745c43f1cfa36da617cc2f1859128e2518491025a39ce50f93ba98db543426f4c5d88563aba585c6172c7a0404b864a178f0e1d04ae58fbe92e330f42ce8c3081931e6406441878e1e1d8431789710c0a061c6d9490186725d723b8d71b075d0ac609995690497136490240c98192092cabf82b084971e6c3b6824b0ee22402125c79b072a092cb1f8771878a3f7a064c76f0f361dc41ca876d01920ac430b93f70ca2192c5858a172e052c2e6148c5d0c5e312ca8684f507963e7250bc0c902ae0ac223dc4010c2e4fdcb1e81bd249a05ac222964682af10043a286170f1a4bb4a7240c98f361db4064813904e254c448040c98f361db406489010eda0f1483d81572e3d03263a4879b072a1ae4064963f0cb622940ab8761130e16ac3a08617080a11ec7e040c9818e0f141fe846505fa22c4064905480cf04fc0339733044a5a2a198c2d5066111ee016847b142d1af662986bd18b1055e3cc839505622c2c45285ab02ae1ae4ba794212b8a196c3a4879b0ede562c5448c5d18521d84387898701161d04b028e8b1895092e35c862b0612092c7478bef8f0e4a92585c2b1072a1db40ab8aa98f3255c2517cc870d962c320abc6b907fa0f14063846505fa28bc0b888b102ae288ca7f4a2f818e0f141fe846505fa1ae403c85ab23e2376c092812322e65f0403d84c1145e0caa458c1712d92619a2d5c7490d7216aa452c2250f4120a67d78aff07622f422d5c5ab09823eda25dc3f717f90ebe31a864e856312eca7383af2dde12ecb2f879909761db491e94210e8a2e4c1d783950d722e645cf88a529fe5b3431595571052295c59b901d2526048c9f59659011639cc79282b11cf52296a108ba50bae15f44c386510c9e1e1c30f92cf090a2292362d5c10e811b068b789e88b7f5cac3608aa8897712ec1d796ee8b4313d48cc44bb8f3212ec1d7839516161b14a2396d7023a5b3c42788ad0b3a5b5c19a8395288e1ae43b785a120721944242864f0c16137c2ae893b192d12ee3cc876f09760e54a23871f18da50841d786b90b7e2fbc5598a8f130e1944552864f0f0e15fc27a861f0c6a4b3c2f38aa1090a22c22dfd421191e318c3b089870ca2320c32787870c3e18d4967929118fa579c2df84b109cd2fbe19a96a1090a555cb9444bb872a31b4a1083af17aa1dbc5f78a7317b2261c3278be30c3e13d425d4c6d8f321dbcb858335072a511c1d786b918da1b2c5278b25161a5a8432b84850ce2555c5894c6d866a321c555811d2d9e16844278485115a555c2ce8c9c8ce3175c2be86708e4710ac6db43afae4e5bfca7387992e4e5bfcb8d86b9075e1284be295312daa1e243cd81671b9258fa1d7c3af2e4e5bfc837971b0c2615cc3a3876d2e2e5bec6368703066a4bf4b958723197a1af4661572b955e1af455547238e461af464e8b6319564d2460a472396ce32846578cb90e463062b93c7990f365cacb938b952dfa539ab95cc372dfa2c2ab93d71b0ede1dc43cd97272e522a24b7e86c4ae535b3c08e884f115a167481c8987192d5c9e1ca8bd12dfa5b5ab8dc5712dc624eab8bc39517ce1af45f55715823a1672b88ca990bae2a821d7c3af07fe15e42b88fe12dfa5c3e8df84608d8b293c3628aaeadaf0e54b6b8ae4ae071db4b81570b872a2f9c3658ae4ae075c7cb7ec5792dfa27a21d7c6b9075e5bec37f97c4adf741bc2b9879926b25beab7fc6130c965bf631d871114455bee1ca879b1852314c5ca8c5d17a2312c62096eb8cae5ee2837c62f20dd0ebe2b983950d720ebcb1a86ff2cba5b963a287610cb649947259329142e247a49dc93b23110ebe3cc83aeadc715e426391890c6a5b8a1d7c76f075d5b8e89685cea363321c2eb8c9c875f0ebc1ca876d23621e6c6148c37172a2a245e88487066a5a82b6bc6c517d55b5689d8587245d400ea459002ad9b58d4b65c5e50c555b260b980ff02e15b1e19a8bc0875f0e543b690050d8e0ebab61c4a300a616bab5fca1f20ef16a483b8126ad6f077c3cb4ed589ce13a426084ae8193100c064418f87f200ac00e90651daa0a540c780d09dc7087c09a80169c971ccc2d54e499c965cac7248ee2a54f196427a939097bb0ce4953474d8e9a2f727bcc57f1ef15acea2896f109c904ee202813b1f6e0daa898c1e303be173a414c6b9098e162c2d5944f226220a2b56c053005d4fee1fa93fa8c571d9c315513182a644c2ae2d3bf2b894e4619c939097bb1d3c3a88bdcad4b18b483451c78c16471ab50c11d0b415a763d6945aad2f04e400b568b843a287ab44c607242d5a1e143817b207545063809140acff18bcb3f4e8b89ea3a2ab3fd3690f2d59ae1fa87610856536448794d52513077494455eb89ea574e143808b1ce550e63a293898dfa3f22914c79b15fd280699381870c5e36ca340d39517510f4eb30811d1402213a1d7d43916ea0ebc5c74395a7120f4c1ca833d02720ef41b5878b240d0e563409389072a0f4c35c84a124521e1c37f920720ae59acaf595d3227559ae9c483d3094259ac914445b88b60e8a8e3c73b0c5e471ab29c407088957c631c80d0ab731e6c5fe50ef888643baa11c79928454e26adc9653271156e69c496b507a61ae4ba783290e224c2c38780d12be20894a108a231f9a01ecadc5663a2ca58b6385850285f74a7c17d55bfab7e) (q (ReplayFast.packedGroup 6 0x30a46258c3718b20ce42bf8a07890e5e62377c7992b711bb631e87630dda5adc6d946bdaa0a1e6c35e879917f91af63a6879917a2312c62c86bd18820ce42c0865526b518063178601140e1bbca4a570f8df23f22b85d00f054e2342a16c3f12bca2342153c0cb054e57923d4c487285a1ea2af2c3eb03b60fc2a92c78b2ec5506eaf293c09ff311f47fc952489071cdc39a84829f831cfca0d48678cd2219cb6b46658cca3f0273ece7d0c9d5c0ebda82e0adff15cc37c8fe8adf719f491c848718e55b5e27e9182adab121c6494c6dadb231b2884c2df05d21bec88454b38cb21ec29a0c79915893e1e7c38db4a17f4dc45934dc78aaa24ea4c6c98d1b9537166e282551b8d41e67f0970e9f0f391c12c8e489eab0cac219845e9e6b186429e469d8c263ffa23fc47f0d393c8611b8e489bff42fcb3e84609bd337fc9a08de904be3cd26ffcf5529663c826fac0d720f109d67c3827504ba098c6ff42759bea09d47aa56cb906a0092b34c79917a920fe06f82ef063a20fc3dc90af2cd1518ea318650a9fb0b14a7e559f9162117a78dc27504de098c78d52e5a5ca4aeaa2bc0dd03d5506e39e8482a6e32c1427a8b18a67b5bf4328521585fe1c4a80dc0c707fa0f1423282fd2d6a1c3c21a844b1e4f0f1445880c693bf207c140450ba6e2129c30c86fd1e4e511402789df2f66028c06180ed0a16406a8d0d30b0c1644fc31789f30ab61414302802b032544fe21d92cca0df4c2c388856d2ca1254624d8950a08f194ca0d405b80b61912756c2090581313e32c96828ddb162c3b186ec98771c942cf4c2d8bae27c202dc05b286927569b884a72f66088c4ef48a58ca61a423cfc61525491a6e36a96ca80b71dc402d46718e8a56b227dd45711c112ce11b8e6e80b301e402c405b8f36016a19dc617026210148e581bd2c8e567a0c3c6fd28421274855857309f65b643d584e080b7016c1d895fa80b71d440c3805b0ce230ec0648799186e31046278915123623a43cc8c371512229c2ce8117022652f4020857d0bae1d44616958b0676508436a88a5015630a40458e8c86772bfc4ea8a8913b219bc62c8659046e241c712869b06762ff4259879f07ee1fa400b887328724f4c24580ab011639b261dc6130272481a338c1870ea203243b686710f3240145ca8c371512313c82396ce985f1d84541cfbf0e8119c602d8b710ce112a6bd984a92e9519c630987510942481c3cc8ead0cb2558462c405b80b612ee3cc882880b7016c3cc8c5280b7016c33887510192195c3cc8c371882313c2be85d7122a244c71284bb20dd25c661d8c2e80b719c43cc8c5302721d4430985a90b5e016c3cc84850af6032490a83390272184c3a483970e064cf45fe405b8c2616a42c4873f0e6e16bc3a4840300b6086489546718eda519c89f81870ce22e3c5418c312342047442788ad12e119c689f879901922e5432b833525ae0844579867115e946865c78a832d9e30c289fc76d28ce1e643098751019244fc9dd85af0af612148d08c53242b195c83551a1866a2e5289fc113227e314c32b92f5090a3ab289fc8e110a24b045ca4ead8226184c2d3857b172a0cd489f92c0938f129c4e34c2d844230b4314873d06864852616c113026a04942ce91a089470d2c14c83f11b7e23420c3c617030e0e942518131080a06f4613d24d02d9128e5b88187830e128c094c1310c2e10140de924d0262185c20281c1025205aca1c9646894703240c384a30ea21db46138c4f0226245482288a7258216745c54c2587f643ea251d5f32f29061e9fb80c90ea2128c30b8c4f123623a44898915185a30942028187037930b62518c2d184b044c09887510192313c6128914989f1ddc2eb97ae984b4114960972e8947185c0648c25189e10140de924d0c2e10140e0816b09464fdcb2344a3880a5e5488d84a30432016a627c0c9184a30b63b68c278c2e4f9492681bd03724fdc325865103c2483400e815e984b04cc0988c3117125d5457941878192236445f8ead0ea2061c2eb8c3d2f4a30920c3cc2d02ea22fc30b857d20de314c57c8c271eea3f14627818718893ab630b89bb0266485c2bd81c1037a3ab40ba848525ea31147e285e9184e187c296864e985b30b461e4129844204a4314873d242b0d046f18392a3431bfc4bc91a1186e2bcc36a8f75186530b6612921518595b363cc935918815a8602993b0ad170844a4656819f6e0da2b3fc31316b52d1e18a8b46a87f0b9ca1f82e8aae330dc4f88c28825704f40958978a93f527cbea820f165d19163cd879917a1190e3228642a3cf0394a6b49518ae648bc8f3981b12a1461e0458283058143a606a9186887310e487450c981aa4322a08c0e52ae13efe39c8fbe8c571b5431544f383b613ca4b4c3f912d10e3e36c838ea70b11d49c250fd805643f28d3c07f28210e461c891a6acbf0f9cbac47b18eaa1ec2889c0cb2225461e01f9186919707444654aeb806e2baab1fc0e3306d02ce0e580b2a33715348cd423f84b208faaf4c0e32e315706b1b97faa6db1bec9b655a38ab25c92ab8c5450ac9551e12f93caaa871bdcaf453eb8f361e646298e1f2b1545663cc9546a0df195c2be96812a853f0624187370d6d181e3038505019a48acad14fbf8e7e59fcb694faf88ee3e7602a84ae8f4f15b4326412d8e7e45641a0812d0f4e) (ReplayFast.packedGroup 6 0x36cc5f9499782725f121fec749025a100c37d95b707f920a62bf857d15391af63cc8c068977100c110865d05264e3c14d8de3094a124c09287d287fb04b406388290d7a1d2409684032e1e0ff44f2971f13f212ec1ae8c99132e309c6d9c79d17a5309e19c962d090e41ac32a973693f3495c61c49e59c5620a60968829018f100c06383c508ca10cc21a8ff3144618e4327482993ca1bbc3a4812d08065c3c1fe88290e9a52524f2c6bd2e3d20a635e95048ea71e6460a46bd8e9204b4201970f07fa088432e938f0536088414986bd0686378a35ec2210c5204948f844bb995a2c7c5568cbb17d2279462a43fd825a1d2437d840324610d8e2da838086bb0d745f0875317d90d763aa8757194504b61ae812d07fa0f14998845f08661194b988f2686bb04b41fe835d0db61c2c1e2845f242610cc21a857908ca112c848412d86c63efc35e835d00b627e4be68363097604e409646bd89761c3430a951a89770d741b18fbf0976016cbad9745184e5efc1b283132eba083c15d86bc89770d8c7df835d06821cfcb9283290db65c7c25d89f92f7e20a49dd97cc90530d84ba8814e897720a41ae83631f7e12ea414c35d06c65c7c36d832906825c9439f93bb06c25d440a7958a86bf5b6426f435d86be0ff41b1882906ba117c1c8836102d9271e3ca916e90530d7c1e2836306860d7c1a08de30e7a1a443c383fd2c650d7e1b188291b660d7ca1c450b938e142a6d9c6fd0e7a4fba414cdb328f60d8c1b0835d06863efc0cc87490e7e1ce4b54950f0f321e6c54488291d2536ce3a483631b663efcba54db38e7a1bdc6d98292a26f3d542324f8d834244da6edc6f7049e3844747438d89420a4a1b2c05b17e2317cbf18ab486c70d8c1fe83652b3d0d8e4c3838d27a60d8c09c8ddb06ca4fdcaaf9751097627e49d297be871b0d941b4878b06c604e46ed934722da5c7c36d8329097627e44cb97bf062e502c7c48edd1e6e3e341c685b5041e49b26edc3651bb60ff4acfc0c708ca567c21984352e6353842254ddb830e376c4c3974aa4af5ed454d4ddb930e0d8c1b28ddb27a6557cba892572a1f4a9c9d29459af562d3a9d2d2a7065251649d28e2b28ee30ac5e98c5b1c663132a3bc79d075a2fcaa2cd3e318562a2c5e9947718b54f8e189879d1cf231ec0458ab6a54f5ebc594525786c60d946ed93d31cdb04e4ba88e6c9bb719743a4836905264f343c593850e82135c3c786488d7b306c53e8c0324ae2ffa1b2c36506c60d9c6ed83a5130e04e435e89970f3a27e21b2c36306ce376c1b183652872261c09c812506ce5d2c8f8c9870e92197414993cd08ee27ce26b888d8f1e193a1b1c36306d60db48f8888d27ee08ac3c592a70c5e543c9a3864928b227ca953d7b32e9512ee25d86bc984f4f8c563488d86c60db41b591f1030e5ecca98878b254e18bc4468c270c054a9e02d9731254d5fb6a92870b268e1c34068550f8e1a543a1b1c98706c55d7635f975ca7c72c645938a51162a2b9c57793e316095f9e0af816aafc75f8c60f526d96322c3c5288ae724da2bbabf1ccb513ca3312bdfd7ab158d27e66268c5516022d3c5e98c5b18862ffc630858113f10d8e1e297bf06c65f144cb940b2fc62c045a78bd318b6310c5ff897113f3083c4fc57e3878a5efc1b197c52f9b1e744cb57c58c2616bc9a3907d20bd5efe1e2805b06c60e9435e97598c265d6235ed5b90d795ece3c59758af572d045b48b4514ba27945b04363af560d8c1e294392e965eac1b183c50dee5eccbdf97c1996e31845948cc718422fcc4f28ab6af7f50e4a3d93d306521e745808b4f15162f4c62d8c2b2f7b0c54bddc2370116398abdacc8517b6323458789e518115ece1e293d306c650e4a3d8749246239b63cc958b0f361914adc8aff151230a462c808b046e39b2bd5c3c506de061cbd557af8f3a2c02bd5d7ab2e97016cba557ab8f160a4c9e697a189ae1942bccc6b9224a0322bcacc8f09ea318a719c23702f6022c719578b860a4a02a25c5731fb141be8378705234145365f98ca91992324c20683390afa1d5c32b914c8c0b1c3c3b08604a39f30ac626921f18bd1816317860b0c0a473c6db4fef8ada3fba9e2c58b28954cae9e2932b11a143be3b290eeaf1311dc3484e2b97fe1e746104997998e32a46108c9319822fcc206857d132d103655b8c21081a2fcc7158cb6aef752842cf57758e023f22bb1d70f2da55d8651184e0aebb306c5588ca319622fb463a93e316d15b56b6a8c7a93f30ce44fc575b98e232fc60b8aad17d232b45b293e3193d5d66386951aaea71bd43869280ae975d14b98c79d2e615d26b31847322c93a5e5ab8c6501162a6a71ece3d1d2e00124cbc339132d4a9e5a78bd318b630ac5ff8971189a317c3aa92a6940318bc0c5873f0e722802ba2cb4f15162f4c6158c4317fe31349f18c5eae6f1e7462d5731999231ec5f98ca916da2adc65b93e318415cae45d8650ae531e2c32556d39276462406690cc94032804b6957278afe1ea2b92c70d05495c6e0cb81db30c15c665b697178f3a2d3ab16c79d185519063209600a78f4db402687f4a71f1becb8186f5004258b223bc477271d36ce39f8739278e11cc7df85032e0a03346d956b798e632841938c8a84a7094c29a55b98f321e6c61b85d718812f36377879b179a52563cd87990c8a))) (q (q (ReplayFast.packedGroup 6 0x31c19f83f70e92196c15387412d2e4e14a6782932e150ff60c780c7002e031c1538e7f03ee1c141b2c33f07ee12cc80742a7818e1d8419f83f70e92196c10e87410e0a403c1538fba831f063c1b280c7067e0fdca16829d09463b8c092802f052a0ff436d932b087e120c51184df09d212fc03d80d0890710fc09c833f0e9238cc7d743fd892623520c7c7d3018e0cfc1b286290db65c7c00b821927a60fdc3f4805b07fa31b40c78483005612fc49e807b09a63c9473e9412927b13a42bc8f25264250740b54483a276463c269864e831f3b8c27284df00f615c47929027031e0a5401784831d5d0ff619f862907ee447c096847107fa24f4a26498d9b7e065249ec017055e0cfc1fb8295058a0b3449e84d900f639f4af8864e927b372c6dd84e70076288c6ef898d038645a23f4c33f0c52005c771829d144e26846df8195087a00ac88f8a2330d6137a3e9c0c706ca19fe00b82191dc639ca259c2a725910d96063833f07ee0ca41b2942d2ea20c0433f92a70fd212cc1b387d289670d94063833f07ee50b433f92a706020ca47fd84b302ce38023f4ca8b1856316c6308bd32f7a2d3a3e9c79d28ee4f8c5b644b3818e0d9436d8139067e0fdca16867f254e0c0419484b32e16533c14f9001265512ce09a8125054612cc017467f867e0fdca1683011cd912ce0928135127a3fec0b38e010db61bdc249869086cb0ca4063833f07ee005c9e9947b096608743e982a72022016c0ca802b0a1219fc3f4805b18b60d94630467f865242fc5638a51160a4e6cbe344b38cfe031c00b947b27a6586c1d2832907ee5c7c54484b3169939fe19f83f707e257949644b4d86522b1c5288b052736022c73f4a898e9a2a24b8f87990f365414adc95709513184c889951a8fa7031c3a483f70dee48c433f801728f64f4c19487d3254e12cc3f48c5b0d8631823f4c79d16da2adc63d8bf3198e0c4cbdd44b38fd22a2c6158c5b17a62d3c04584b28fd31e745b68bf3198e0c4c11b8f568fa7005ca3d965d0f361e646148c41151230dc5a6808b0bae3a3233fc0c7002e0cfc1fb87490db619fc10e902f0e821f4c1538fbb20211f4e06383f7067e1b6c3f48017043a1d2433f902f0e82417c3e9816aa0bf4934a1883eca05f031c00b86db043a1a14a3d8329067e0fdc3a4878d205e0a9c808805b2e764a9c015850920be2db455b8cc918c231ec65b83132f91417e02d92a70f3a316c1b2cc5f17a60d94818cc2b18be13d4626502f8fa605ac92683f107da0a84800c43f1c671e4c500ca230c9d1f4e03d84dd1cfa3c020d9d32103661e5a063ce33018e0d0c80080c7068604c43e98611080a1d2450091cb21e2545a800c0c702621f4c2028a012ca2472cb9c95169e031c348004ef5960a1b2463d47a5961e5d9c6444343880a48d409883c50f4a0d0c232845f262e0cc60278330930730546068c01180e260c60c47d38fa638ceabe80c68fa7031c09884050e92185cabf81c1037a0cec04d90f10fa6545c0158739264d0816102940086df1164757412d9f3a5f741b740c7825a2a4c0634bcd89ea0d92549d189086a0c2c25dca23075d04b6096879f018d04b625d812d018e2a4c382805b1992308455b8c7b1982195c9ac86ed192654cc65b4a938976031c096870500b62ca43b186ed20625c6c1948fcf1e0112ee063879f018e04b425d87050f321e745808c550d9230ac9ac86ed1872121c8e748f3862a2d3a25dc7990f3a2c0425d812d018e1d8c37690312e363f3c1948b4f062a23ca25dc705025b031c549812d198e2fcc6108ab71652318442e817b0dda32da096c12d0806031c3a49763018e2f3425d96d2979b2a4c3ce8c5b16021b0c06386db17a62c0462d823715162ffc3b186ed2da25c6c626817b1dfd2a4e0968403018e1d24bb1879900b6031c25d971f0f36314c9ac86ed179927e63cc9228897704b406386ed097504b6063812d2da5265e1ed91eb0c5f0a0c302c4eb22c904b606386ed025a5f0406386ed0ec65c6cb6883292f5e516418a8c270f3a2ffc5e98a8b189a08dc0bd8ef4825b031c37693590dde04b4b8f871f0f3e5254a82412d818e1bbc3b186ed2e365b443cc92290f3e2554ac5879b0c8a31646258a891c6630a2063c9f9025a0f3c38280c70c5e1814b3989e8818f265c09689f9079e1c148188a93205e031c8a6502f932e2a4c09689f9079e1c1481891f1018f417c063902ea3e3307c6048c13180626bc60b514d95de30843648c16a05f40bc8a6505f825a27e48188a93018e502a817c79d205e2f4a617c585238e30ba817c3392c5a2a2c6218c5f189a1d5c32b817b0b0240ba54ad6fd2ca12a4e09689f9018e406a414c8291526160454a50318daa5d3a80dc70500b527e6096901b13f13efe3ab903093f304b44c383290e0a016c3b08fcf2e3627e47df8f0196da308455b8cc918c232dc143817b06263c027dfc05b2e2e016c4fc8329062a1e74479ca8b17fe317c4798c4c9e4f417c2d749f986522b1c5938aef14a24e6c58c88f3850e05ec780440d8dee59da1fecb0516322c7c59389af161d0d9697088f31ee904b609680c7132e0ff409683cf130e016c1ae8c9913f20d946138659081a2f845e18a7517ae4bdc5f2440d8cb238ac19c8a9d11da1b0c2064c27ae6e331a54ec2370cb2442a206c85f081927e602d92a693cb) (ReplayFast.packedGroup 6 0x299c19a8751043e1d141ff86ff2b6e2a942bf8dcb153a2aba6e5c6ff24f50836115820d1b731e6449ecdcb288e0ec45bb44bf89b605ccb6497d8841b0a4c24286f7055219941158745041a1e645bb8a7317b2047425f83ff0fea56dc5e093f917c512fe3cc820d05260aa41158b7717b24f34539811d15ca135c2428b3f04164d9c2eb83af17bd08363cc875105264f3426686d5094a121437b865d05521994115821f0e8a08346dc83ff0fea5c0cadb82830536378c25f893d1c4a2a2455085d72cf61dda712c11d2aa25b3a49ec57b127a563a25fc3350ea2322c5868a99180e320c11b8a8902f631f425f858110be218c48b8857118a1ddc1c085b50bd136e61068799279a0a4c36a84d7090a3844154821f12aa36e47028a4f14b618a42eb83af1541381608e96cf109e22b42cf9651075e563a6dccc8b161a318c5aa8a99046e082c0458e58841b1e6414993cd099a1b5425284851c221bdc32e82a90cca08ac3a28bb315b6299c5cf8237041a0ffc3fa97032b6e2e0c141829b1752378c0bd8a89097e2e9442f88a9297908365cc8a6705264f3426684db09ae255459b808b1cb239ac7338db9041a1514beb4dfb961a5b3c5274df38daa53ea102c42b0ec60812636d093109918a63a895bd29350aa63328745094254c4149922f28061cec36a83930d221e2463693dd0b0e1cfc39d873720d25bbc09b8a11146e18a487182a898db41a4b7785530af231b26efc3ff0889372ea238ada9b770cdc5e04c6d9fc2118258dc6ff05d127e69608355282e2f62442cb9917522214a7a93949343516c7128b82910b2cdcb2c94748ccb016c149849d0cc91bb61fc829d11091abe178844d2475199602d82930d5e1fd433289a113f21bb4adc49f980b60a4c9e684cd0d5e19743a297490536378c4fc8a898b1e24f24fcc9a10cca56e24e3c78b05d1268602d86af04561db44d047f5a6da01443fa49a1855e4f34149866f09ae136c1e594671c223ce47b18fa1042e381249ec7630d891f4e0ee80d08d5f08ac5b8805b04564f343b683cb1c2208644fc4665871a016a25fd1f907b60ce45bb43bda53e091496842adae06228406082ac86774ef4990429f853e4fea115c76d02490886a6d845907d5087e35c93cd019108669e6829309b60ca4997418f98ca022c5ab4125818e3f3409241398536221209ac33b273504960638a89024a1abc0ac86352a7d049654480c720de1d24063833d0eca2a2458d81352cde04e4092822b031e1ab40918221079e3ebc272418f818e59bc092821f04321d9419e874922e6510c0c7422b95121a9458d8135018e1d9419e83bd07361d24b378139151252240b08441044243bc1e78faf0d465d8209ac0c7067a2c6c54487650e9208ac1248665097e04e409281352232271c3c3951a897f2c6c1158a89018e0ef419e8749123e1f4c25f822b0e922a24063833d1636048c3b283bd0cca1f4c1b58789138e05440b447d386d61e2c90389a12769199611586a5151108ae58d8a89018e1d9419e8749127a04e409a87d31fe24e1492a847d045619923e9c33d24a61f4a115ca8916361b541154275ab721e6c3cc827515fd271e32d89c70d152d3603d84e49637031c1de8a8923261e2cab04a899512031c1de96292496464a544ca89273a031c544898723f604e43b287492bbe2aee4d690509513031c1de8765067a1d24a83839f127a04d40b08a890db62aec58d82191ff244ac2724b1b818e1d9409a813904561f4c4c38ff09577031c3b2833d077a0e6c220952d23252a264c38749127a04d406383bd0eca541c19e8a89043a3fe409c89c7073611041cf816121de5d82544c0c7077a1d9419e893d026a04e4a83874923261e244bc978889cf01ec27349c78d0611da4d0c0570b5d24f606383bd067a0dac3b2839b088254b2479c6a52d75206660184f5182518a6314874089cf15b427347e98f3a1b2458047d38e92455234fc6c9156d19fe37e93ee8c53081c50f44bf8456206225dc79d157512ce9df8650825b3eeca0e85d0818f031c0969189087e0cfc1fb95650975128e28a850f1cb904b606392a90259120e5288b0501162b1a1b2cf1f1be609546fd4017a78e005a19dd0c306763182096c98702590cee86188f283671c1458d412d825a55f406383f70e9204b430b833f2a2e06cc878813107ee472a0d9c0c707ee04b40d987492b5a1c0c153c70d29c906ce063812d2976031c09683f7067e545c110833a831f049409a802e825b031c0c783f70e925dd4096418f854e06cc063833f07ee063c241942c854f031c1fb812d0e925dd40d986db018e0cfc1fb818f285a0c040968329054e016c1b281f71ff6059c70092a6854f031c1fb87492e1d063e063812d07ee1d24bba80c7002e04b41fb8749031e06ce063812d07ee50e20c7ce7f03ee5c3c1b2412d825a031c0c782a707ee0cfc3b0942d052a1c3ca8d8e8b03660ff64e380d0825b031c0c782a7067e18a400b821f025a19fc19f83f70e1e3a2c88980d1144601ec76a412d818e063c153833f0c52005c10f876107ee1d2433f812d07f911d67c892ba87fb1c3c745911301a2288c03d816b09c25bcc34f412d867e0fdc3a4911f025a11d475b42a7831e031c19f83f707fa50b41538483ad42031c19f83f70ec21d24b4b8125026a45cc3a08ff1005a1c14b8542a78ec2)) (q (ReplayFast.packedGroup 6 0x2e0c5bb8bb3173e094419c86550efa3ca68c48ba490930a1c794441f8c521db409288490e0a107c60a8fa18f322b145728b211e47084c9b14c158f322b6a20fc76d266a10ac02c88490e0a4f7436d94e12c820f343148125088e0bfc3cc844b14f208447918deb1e7a3c3417b81c9083e532ca2b4a79966e2ddc5d98fe3291d18a602c86291efa29e42f991a10b8a1d4c19b879916c632f46378aab193a4d2465545c588620d142e287d494f301647be86290eda04944248b3d0ea61e645b18cbd18de2aac5f38fe329360a1c045912690930fd4215890f29b24cd4b2081950052007401594db20c91df62eb857d26b518a602c8b3d00b23df43be86290e0a184c02c876d0db61e6402c8b6318de2aac105808b09663982314c6290be629e43cc8aab193a0f4c64346298e0a18a48c4840b0f322d8c60a8be71972082c19b884906fd1df602c8b3d0e0a1f543b680591f421df4a6f4fa19efa55ec314c79917ce2d8c8d886289efb1db40928799175d29e653c8c051816175c1064f3986423b1c28144bd877e12f273ac7471ce93a1614e8969221a156c7424e758df61a72739ce730d8e5682739cac30d9a2d8a719c211166d313e243867c8efb184cb778dcb189e1164128877c9b9713640b385ae989f256483496ef0aa6184c1fa846101e659043e6910d07d6522c1a5907692b304cc83d92052c8e059cb1e434f9a9e359412c8cea84eb15e4c234219869e4c520abc34529a6494a02cc0591b9601643d8827502ae016410c87690cb637cc3d0927b0f1225647e789f91c6525661a285a1aaca539215ac3fb2969086602c8df3043208ac7458219056a56e410c822b043e39ca15ac05902ae0564252862b048e47b213ac70500b3168402c895900b23e442d04059989e1dcc15a8c4f074a168410c815704ea1bfc203839300b20ef439a950712f109d60ab8219189e0ad414985a11e720ca41d294e52afe3f3c184958b04ea591c73a42b58b42215415a4f498dfe19c276acf5320950ad615a8773189d0ad67a485a10c2e3b540ce821f1f9e0ad27a4cc4f1daa0e942d08ee302ad3ce61d28ee387f652ba1c1c15d0705313e2d086172ca63e442d08617254a0864adc85a11dc6055c10c822b043e4d944898617254a4c2c79c8eab0f3250d43cd871f0dde25c45ca8919989e316215ac6512f42136488b8f491efa3a3415a89189f234b7c87d4f39a59a594422091bc80b3026c0978058877b0ef417d409181b60242792c12f2b253b8e1498ed5a79a168475bc6172f4139f657d83b7172139ae8f094608b43055c73e91a1261639ac309821904563aac3cc94350f361c7c377864b2d9a30a45ca8c5918960cdc30f85810cb21682755c765068a10ec7118eaf02a20c142e04e7d871a39aa156c04d055939b63b283f9087651cca5a4b87970e3aaca798b8c9cd708ac10c8e8b1cd60864115821f1cf939ae0ab8e6d1cd6055cb01865d05260564925876b0dfe4ce409c8de29cd708ac10c821f1cd639f4745c7991cff1e6cafe8b949cfb56e4739c79928461e6c61b820d172939ae73581571cdb24ec31a855f285d1a6608e86989cd7255437b865d04864f3414984d704320ca407a81571ccf4c2c7804e599e3e0d946f34e3389261d147a98a171bc504ae39d812b2e65116e831845a8433055c218821887334904a38929f0731090e34884db0d19086610c8157048649ec3c48ddc848710843b283bf1d5e4854184851704860e6ca838691068e378a303d689242e489c2398606827b186c09e81c09c0b186ca614bdfab4a268254ec6170802565a54ad5cb26190e66a0e839893f30d1c84649a18c2e2c2c9804219871a055c4fe8293279a08ac10c84be92370e9422f4219877e055e1158db902ad081625284931fad055e10281570f321bdc10287452042086491448858e4a1b8242ac6ff080e19c23d8c4a11be51a063408b9e85531bfc1544219843208140abc15700b51d46a79907120711af63cc8ba88ccb1e645cc42198cca1db411582050dee1d14ad783cb279a384410c46658dee0814154c74520410816102822b1b71083608e92f328321dda102c2a90456087c1068799040a2f645bb8a73023a1c7c1b18777122a411445389f886c72f642eb877117bd08161548799041a1994115821f0e8a08145868b9f18c622141ff86ff2b6e320cbca836324f6322a1b1c335191e1d4411b86590d7a31f42c0836329224ea235ed57b23121af420587b086c71604483919910aa0d8a442ca99191e2d54a4d808b0416213441a82c105060a1c603966b29b2243c9b093312cb508161158799040a08345c987510cca087c3a2888507fe1bfcadb927b2cb22ea45d9857f0cb216743bb8915117e2682442c22b0f32081456d820d1726199454e8751043e16743bb891b11d22214a9c8bb2910b37cc54a8485110916762eb877117490816332820d0f322a74b67811d109e22b42ce82050ee23292102c665041a1e6454e82052d9e047442788ad0b3a38cc4c38e590c6a4a946e3909d0f0e381439d94149cb32c4c5ad958f1942082c32c93429c6737cc2428e25152a38ca102c7510e8a0ffc37f95b72d9e214419a82050726194c3958e338ee2563a102c74507fe1bfcadb8485094a3894b81857b2b1e08148c44a9d8456087c5598a67149e2a7452d86290bae1dc45504a9d8456) (ReplayFast.packedGroup 6 0x2a62535ca6f090e385433e8a6b11be55ec456832714e12cb6456832695d3291c73a822895971e645334a838c2619e253bc4eb05061bd2523cacb00b2031ca8242ad855a50fa33cd51b0182399a063c0c7159617063b681251d15167e243859e818f031c56590988b53083c160443981164b72063c76d024a16a433c9759018e51543b2843908761d1c1a28a830b824eec3a088d127a91706309843b068a16242e083052a3519e62d480c715961e643cd83950e3e55c450995b88b531e6c33c8b31165a2b2c06394350cae0e5430986ef066e4b5c1088a4725ea235c47088512176044c38f96830af616a2523d359090a446c91781130af642ec42396830e9e2bd233cc79b16622cb40638395159619e419b8a7725ae08445238ae925ea2384428966115e52ba62438af294ef30d454391a1090e04749fc8c488cf32fec53b8bf50cae121c08e867915d12cc63cd8b2d1726195c0638acb14be2dec3b28b3117124d645418b8b25ee2e32598cb93072a5e9446b87ad23422e1a596c79b16592a0e3a38585238e2a0a596cacb165a1e645ca82110dde0cdc706870518b1031e565876d1662031c5b84b318f362cc43658acb00b601643b68b3306a208441e58f3b0e0a1b6a599cacb0eda0494b974b318f362cb6afd8acb9596012c56ac3a52a5d2b3e52b91e309c129e6a558a7895971db40638db900952aaeb52922709b2506a53ccad507622dd21a1d5210685296e35f8bb694131e6cb6649f987525a2a2d5c33d0b551aae12f86aa93e3199c4fc46698cd25b5a2e5c5870b95278e5048124871f0e3ca3446ad898e1ab24dec103271911ee4fe847a93071b54b72496587fe26f21f0c3e12cbd1fc636a95be8efb0394867475389b6579a360d3b728e11aae2a293ca8c5339ac3554591868e45d211cd79d0471053e3878fe080971b043ca862900b206cc0a7804b0e1e3f844f1918c809701640d9814f0c521db436087950f2210ac025877d1d461554978404b8db61e5421986110ea61c4c2ad85550abe570c4b285910802012c2718f25095d012e02584de8efb10048c680950f0e5d0c0e081012c311d4e30886fb231a3ffc3968ff48d8318a402c81b3029e060435ec32324e518a602c81b3029e18a402c81b3029e0604b20814b2ad119d63ca864a8c5310cca7241b3836603220a7c6292cce053a314c14f00b218a459e86bd0d821e645728aed149e2c0c33a8e7526b24dfc5928b13162e195c2c0817b2a924eaa33aca4f161a37ec243884d1c4a237439286748d831af41ff842b2af6243c20f8799162e2b945818b132dd62c9235ec76d024a3052314c6bd0c521b0410887990efa1d4c30987f1179e0cd4706933d19851fc610897551b764b5a3eacab3183a42cc659475384221db40928753122a4d941b19755191e31dc70d8c1c8efb01640a786bd0c521b043cc82110eda049473a8753122a4d94382877d23122d5419b90b71c1a213c45696b68ea7084482287f1216e5a2c5b746c18c521af40a7876d024a01643cc871f1732299c5c186c11726195c2ce935926fe2e9497b8ba88b3b1db40928b9f0b3a27c2360c76d024a39d43be8b9f231230b45d24629829e0ffc2159335083e0c8c3148eaf237e223235ec14f00b23df435e87990ea631bc5558be70faa32f44c1840b0f2a52cc3608cb89307462464e83d3190e260c3878db714a718ecb3849839972196497b937f19551f563b68e750efa321c8c483d319391df621a83ff0df61c1438586db2da23f847f98e0101d20ba235ec3ff08564cd4abd890f083e1e646378be7193a32ac65e97b90cb232e4314c70f25ce1c8a20fc29d1dca279a0a7c41f0eca10c431485f3259a1714b8d86bd029e4d0470f8213122a1e649b28b1715da293c5818deb2ca9053e314841f086217cc96685c50eca5c6c35e876d00b24bbc30f842104221e643be87d51f9e398436d8eaf242a053c06080a88fab18a420f84310be64b342e287652e361af402c82110eda1c1436d83bf1e751df65ad8b5f14b62d0c4c185811f3638543098f928d7b1db409280590d7a1c1436d877d182a083c53c477d9de61e645d48a6702f62e0a2e2c431259a1f5438285c48d7b2e4c32b86bd0efa29041078acf15a22b4c97b8aca8efb11d4972828716fa13d45bf46bd9662294c5998b3525ee2cb220fc629083e1df43b086bd1cc23b4c3a38613185e5c6c9a082130f322bb45278b03162e022c0bd84b31c613b4e9a082130f322c345768e1b160539863888e610c26546a730c6290f3208444c18e1f122a4d945a88b55066e3854a9d870518ee121cac34b55981a175c6034b518e1e462431a916f1fc1260e5a88b431c362d5235ec76d024a30543be8761083e1db4092862914f2083c4c18747185e1af4b8d879917062e645338deb811605ec71893bf2ddd260e3b681250f321c7c5cc8a67173e022c24389f10bae4ba45d28563075d1df6314877d1f421df43b680590db6107c0928629088e084479d87991e1a2a4c7d789830c2641a4b779347096641f478c8dcb1cc23b4c7798deb2e263e324c1c0590eda57144c18e61066e4bec706808b155d3ebe59f8b6716860ce4706477d8eda049460a876d00b21b6c092841f0c521df453c820f20d25bbc7868f19277e3bcc73087990342299a53cc799166d1df63b680590db604943cc871f14f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c7a983830052198423b4481967a2cb491742dba696114c0ab809f07721bfc30a90ab093a192c4c382db0cf218e4240869087730ee43d94bfbac6a1bfc0ae86930d16088c126415d894a124c0ae8de283771d140dd4bbfa95a57fa1dac3b52c550d7e1af960d18b51fce73f87f2972339547778e551c863a725c3c6ff261a3bc432e82ac873b4a7cb0483ea87073d4c1c1424d8e8a1cec32f824c870700bc0a895072c120e72126c76b1ea60e0c017415d82ba2b545df824c967b1bfc330821b0d212cb639d93f5143d2b3e2af8ace95ab1dac59649b3a61644fc75544fdaa0a5dda24cd64b0e81114e1d289b302af055c56a8e8a876b589c1da84fc883b184cb0b8a1f0932169a1dec7990839055e4c381570c2e558456a934b2c5604d419481571f22573c59e86290c2e4a94aff857d074a19e4ab4864b15b20ef4a868ee31f9e187c78b8f712702114c62b4b3daafa055a2e0c6170266129c2d74157874a055c9ac902a877b2b643149371206213d41d98baa82af4c2c56a8b87074a0ca41de87110e1e41bc0688157081250e45c84157868a10ec2e081570e0a41d21decad5170e4d2c09a9397077a0ca498583a5030e18a404589870fd209d47338ad91d563f3c73895ef050e2cf25efc62b048e1b5426387452aae513c9108de2976f184ca8a4b8795aa027c9a587b296e31e745c74b5f8dee40823f4c7ab170d1ece58f8bb10766315227fc60f09fe37921dcd49907720edc5c7441d963a0edc5d743bd96be2ce2095d5db025506ee30e81ba85a7125c2558f52813f1dec092877b077a027c1d2952f2add027e1d2952f130e4c2c3bd83bd2ab6027c30b957f2ad24fdc32595610cf24b2c2b186290c3e2b647558581083a4e0487d91c0813f0ef43bd83a52a5e56ec3f483bd0ef60e94a979323176e027cae7811d2b76261caad82d30c2a18a42438b7085a715fc1d2952f0ef619bcab092a50cf2192c36d8ad90c3e1ecca958629090a15cc169409f877a1dec4c383a52a5e556c337861326b2558433c864b25961b6c04f8ad90c3e16043148657257d2ede1de877b074a19bc11495992a5e4c2c09a832916fe1c3c388956101a218545c8c27500f62e1eba8817296ff5c7c36d8f3696e32dc410897ae96f70fe4a5b4b71a8da19f25b7ca510d7e2ac234fc69f14a12d7e56383b3169d2d6e55a811d19212d56646811d15612d0e7e39636967b2bbc1d98bfe87330e643b4941e966b04745874ac596ae047452e49b387fe5b123bdc3a50ef509be1378e33158909be107821315b509a61348f1b13663782134c26904ae09bc6f64b3382f62eaa598c17b21712cb61a4964e95af4c542844ad38f1211924e9c79d1721254672b859e90b32eec35d8bb48b831d944e9449b868a10ec90042538c32094c79a43bd8b825ad424d866f077a14f6114849fa7ee291a24dc9fd0b811126337949e877b08ac1de44438e020b5c52343bdacce3a2a1afce7d076a0ee456b42d386be435a04fc09f0e02126c2e582d3072e110c4a88245252a0ef2221d22f223642b489d43978c265afa169c49b072e21642e5812723761cdc39f913b053601ec0b0986b23060e7422484df0886425a09ec09b0279027e04f849f05a513f61dc8ad2892b1864334849509fa0b3429e49d38876274a098d0cb1dd102760d98a71068619bc0d98a71080204c41e295d5013a48fc8d64a719b7229c229dc61d0e021004a028dd50e662ba47ea80a1247e5c340808b2d0a761182596d6190f2a286a574c42b2a9a51aca6a453ba80a1e5c0ee82ff1466066c2fe853a95972a648204aab9d0a43fa097c1f723bd0276097809c94e34fdc538456f88024bc489789e90ade41e2538c1b30cde0fdc35ec6bd14e12a66016943a94ef56a47dc4a71a46e06044c392f91e9929ae5358fd694df2a745ef819a87ef08a4025436387ee0d8a536d06915565bba535c2a320c9199638086151ffe1ccc3978664948b175c5d249cd8ca629da3eac3f50c2a44a439687330df210ac80593612aca53540ee86f30ada3fbc29a92d308c106ce9fb81b28d3321c489c4665853a480476392511f7106ce337876d024a06ca2dfc33f053a289c79c8dbf0b3b00ac0ca4363ac365ec419f942c83670d8c06481b30eda1c14803436386c606cc2ce85bf148e0824b3483350f324b5c63b459d8e0a0d8c0d9859d0b7f0eacb34459d948e0824b3483351c1a1e6463943638cca06ce3cd81b306c6291c3b683cb0f32016c38293d30c8a2bfc62c86db25b10d8e6dc85bf0b3a291c104879906c61d1c30982291cea4d647ff82d7266a4dfc27d8e0d25ae0d4c6618ca5196630743ea88470ec216040bd840b139913ee19b96c686c7291c10487990d3213ec1b18335291a4b5c42688dd0cfa121c3828c8e86c72f64106870506c513ee6458beb09f65bea34cc7991c1a48e419a88df11c22f644568851090e1a622cec799148a16743099561176516763cc871f17661c142ce4a45948e082491c88d711a61e6456d8a5b16ed16fe52280c90e0a16fa522cacb14d60eac1db8a4494d72b2c523820914d629b419a8e0d20362a12535cacb14d6291c1048a6f15d20cd496b8799156529be3cc8a7294d7291c1048a6b074a0eac5368a6f090e3f7c33e8a71165a237a535ca47041229ac54c8a6c94d729ac54cd48d0f32213446e867d090e) (q (ReplayFast.packedGroup 6 0x8864c38cb10686328c1468bed024a2ed419a8b6905b22ac43c486f70dfa331463a93312692306ca6f94d9085606542308029069a08821a1c98719621e7c63a83432af6306a1a1cb6905b22ac40458125176a0a345f6817b254a184c646920f05a61fea18fc3a916450b6616c8bb52afa0d0a16cd57d16d20c7c16c8cbb16d231d41468bed112255fc6518959191a47042be956920f6158c1d2851d2a4e0214427963d115a044c2cf43d5890a160c8e042d985b2256464642d998ea2da418f8597069233145b4885f11820b6460d957b121e536464c94bf19610d263a28b5e863f0a345f682d39096526c591428d93fa0b4c04f84bd18360a340928bb52cce2da45588c75011642ec42787ff035610c4966817b19610b4e04f84bd024a2ed4b3383bf1562044c5aa920527761eac5a18e38851b049425e8c1b15620d24658817b176a0a3465d8c9d013e0b4c81d82830cd20c7a1a4c3d5051a327425e849723ca13fc8db8029003a0d2424b8a1b07fe1be43c78795074608b417d44978c1e1be43988ffe87ab12f460d8bb5066e0a3465d8c9d1562027c433959b216e211c42d831f050625ec81d83d502ea05ec2058cb123ca1cdc39f95e2863f327425e8c1b013e125c658883b1c3a0c7c0ba91b70e7a1cd4854840b2bad125e25e8c1b013e42dc42387ad193a1be4558817b092e1bd427585eb0c3e4bba24bc09f097a306c558817b2152102c85b88470f5a214419b86530e7a0efc5159643194661ac8db85811e0a17a42dd872a85a70844591428d993a2ac425e8c1b013e1d1432e8125176a0b4c4958ca32bb2125c149828d04123054658866902f6276a24bc09f090a129c24b8c8d16aa384c9fc8cb0925712745588293051a082465890b702f61604423903b0f5a181614186050bd90b4e25e8c9d10ce2da45918ab11836027c5da820b2bee211c42d892b0f16257c141929f207645740ba817b19620a348f282d30e6e102caf1495f9646027c5b48bb52bee211c3d6820b0cba1be48b2831f09d632c40bd89a50bda32342bd858112bd24ae591809f097a306c5b48bb52bee211c3d6820b10ce197437c892b0506459418f84eb196205ec4d285ed191a15ec2c0861912bf257c8f78ca323d246a2495cb23013e12f460d820b0e8a40ec0bd892b1961327659184bd18363314b338b692d6a2ed404f8179198d0b6619b82872ebe0f540ba840b03023a5430b8401037a044c0df80eb010a27441d2830d05b22da405394391976084c636835a85b3060430b8401037e0b5416c9653164632ecb8f86db0422353c8104c5ba84250a25b9c7b922f92d1e53a811d17b50b6e16d8de895a32c145cd820b16a5106e2d9841a90d30edc5b9485987520ec45d34425962a0eac568441ba2a2220c45c85dc878317f4b60439d8aa65422088c73b0e7a04421ccc85917610d3e5628b3885474aa41fa8c5b00d60e641ca83f50e0a316cbcd83c1013e1b6c114804b0546353c89442a38732027cbcd822900960f0438286db07ea316c8948399072a0fd492082a3068a1c141ce82a12f3610941b98d911aca315c17b841b10d242bc9b58b47069e5cc46c0441b872a10946c883cd088e0dcc20d43998e0a5e6c1e083990e921d14b8f86db18ef08a46a787f58fea5c8a637d631044d1fd63fa97212b322ce262dc78307335e6c1cc97a30d810e66212908f084a0efc1cc4c57ac8211823facb1f2e422d920ddc401037512ae255829329e11bb637f865d2b660a7414986ed063e1fd21dcc3b924290f061e094de989356cc20f4c418d860c5411b90bd293530d6508945482f30c540bc49c5842253bc419884b11b6530439389c482f3082c0bc4c2f8422520a0a8c15118a62be418a8b48985b1c3c9858e82982b088c10d802e97f7027ca334bbf84ca09ec6f84b8f9c063d641338f8e970f037403b4b4785de09549b54b3d8f8a21dc85184690d52122c34a866f0db5112622497d5171e082c5a44ad98ea64b3a134c269265d0dc61e383709587027402d4ac1a472470433e4aab99622f9411b8b18944f0fe42158aab083d2756513873d0641125610d86fd0c32125409389d4937b195c72849a5823a05ec787940723d5019e25080668f6704cc61291ca8ef7013c906973905ba3f72358c5151fca1aa2314c5430a1e249225fc5c924990f961f2925a88fb1f8c43e85bd0a9a54649c54477807201c4bbf80dd1e250d964d681fa85b70b6c23b847d04aa0d942db8dce88fb379c2db8dcc88ef3c7c135825f1d950c5e065831688a711f4c3542db85b616dc76689a51ba10c5e05f832e85af0b5c1944225844a2b0457a8317162508961128b4718810ee606790f8876b0c049ee82de87074c54281436d81e219421afd0db2ea10b6e1b28f2e844b0c6cb3f421d80520074117416f9eba15347b2415782ae014c10e824d1c4d055e19e874906da0874112824d0d6105460a88313207d054656183171639027e04f877b0249027e229934b013e0ee40a8885502ad05460ab809f2696114c1dc83a502a20b6c5fd816f0b0640aa0b7c4a1097d054637f87690daa4b3c93d865b2c6a12943a9964902a226f40b742dba696114c5df809f0772055c1d2835f05b61d94736898707062cf424087f30f324e5c1da8e672bbe549403d9507170e05ca1dac629076a2b6432c92f71c550e0e3a284a1094a) (ReplayFast.packedGroup 6 0x5b62303c6071e2119a6c10862f899a3d9a303c07d011a3d847b285470c5e181c059462f811a3d8406987b51132159428a8f5b099e45ec6f7460780ba01ec6f746019d7217963208f5e8aeb069483f966c85230c440f5408d81a603b40788e651bde00cc0388f110c021eec40487b70f861ed43f680f11bde3c440768e6501e63d4406980c1011a3ae40d2933723a607948648f1d055e11347a5928103ee3d641e6924702fa3bda046cf630f6e1f0c3da887d01e237bc0768e6500663c440798f5101a602fc2f282911eba181c286862f09ae3d6c8a88f650c82023489090c9055e15d2320c19d03423bdc08093928c5f1edc3e187b91bde017427296b31fb61bcc7a592ff219205bc0d085fd1ded18869a98ef68c0f23f406c82af056615d678e90c11e950a4623c87b70f861ed441380f11bde3c440768e6501e63d4405f84d10aea5acc9b986dd1e960bb486482b3033a06841488ef7079a5b240c945e58f6e1f0c0788def01da39940798f511ebe17947ae84d109963f4c7ad8513239a4d5406c82af056619bc78e96a11e9517967b187b510fa03c46f7805d01da399403e8f1101e63d442a4969f2c7e16cc2f24601839607242f2cf650b771e547ac45afa2223d622d1d17d1bdd160e74785e48a77226440180df03d60c6c9c3451d9a261e3227fd2c3216d125e04f8a7114f10f569ed8ea685770c5410786c905750ee61dc8e0087271e7456642d38f3a32a2146d3f3177508160e48888835b598442387ad10b647ac31791f8827f15fc08e949280d3186c09f8068834f309c0d681a718360b4c102835d051a4cc42aa9670851b0e4c16981a7183606b41ff8615051a50e45dc884d1976199439988ef198a0fac32b95008727081416981a7183606b463a835d198a0a3442387ad121e55ec6588ca309ea1604a2d428d840a2ac41698125176a06b41ff828d17da5bbc22f85a319190d764b48ee5255d081616981ad040a0d0e1919244840b0b4c1468bed024a2ed419a81a7183606b41a1911501863c046628eaf0e721cb439a874b13ea1d8c9b08fd11962328c141829918ea160427a93ff0cae32ec102839306fa06021a1c0cd030a443414e871285a7069c2158c1a834f0d746628125176a0d0c55881ad05a61bfc3a283ff287256dc34e8c75196232345aa84f502f6069c8f5903521710d760928bb5035a0b4c37f874507fe0d0c55894392b6e39d463a8cb1191a2d540bd81a72172217c43188a90ffe2314b1d81ab0a2647aa0d3c1ad05a61bfc3a283ff2b6e32c42bf8343156205ec0928bb5051a2fb42238a2d1252102c20b84152312328c22f83a52582069c7cd884f0c421ffc6fa81aa868706b415482d386ba2ed416981ad06861bec65d828d17da4d3c24b88e1164621444fc435d85a606b41a186fb0e924082169cab106ba04945da8b5505a632c464681ad06861bec1468bed197605ec591971f0752084482989a5139a40ea1aec1ad1cea0d0a169c1ad06861bec1ff82d32e7a3232169c2d30b2e06b41a186fb051a2fb41ae86111ffe1cc4385864112ca3fcc1d283d52582213446e8497997606b429d8b232e3e084456043d5835a0ffc08984612ffa3f821aec5971976331c1a1828d17da180459191c107524baa1a1ccbb079a0a3466283d5191a0d0c2758125176a13fc28e874b06ba160c2c584968b070a3465d8cc507aa32340928bb5068613ac1e684ff0a3a0d7465884f50f3e31d227fc57f09fe32c228eccc70cae5a0c46b940f164513fe2bd857d19461d8c24bd1b92bba18f43c187970c1210d433643439976331424b82d310960a341a18bec892f23d4aca43d59976331432b828d17da06b41ff8125176a450463a937f19624d64bdc8ca2868727e4591431f8e8e1a7216cc3152936082c63642d3824a2ed20d6c2d9051a2fb40928bb5066a06b465d959b063e0b4c9fb8c74863f4fdc0d68cbb063e331432b81252b360a345f68bb5066a2da416c8ab118ea022c1a18cb109ea51fc24283d519460d7488d85810226553a1a1c2d9063e243c303431f824a06b465d959b051a2fb45da833505b24fdc63a82d3063e4dfc658431f85b22da45588125176a0a345f68335035a32ecacd93f718ea0b4c045831f183605ecb779069277e3c641148e30863f0b6418f87d518e90c7e09281ad1976566c1468bed176a0cd416c82d30c260c7c08992052dce16ba18fc2d916d22ac40928bb5051a2fb419a81ad1976566c04583f506b2213442788350ffe26440d5828302ea10ac1f742d38a1a32345aa91c106b251b442782218cf622b461d41ad824a2ed416c8ab116d21d1411081ad198a197416983f525fa50e43098c7512aa2d540458005261a0d34080900a85a706b4662865d0442261c65883431946160416c8ab1051a2fb40928bb516d2306c0bd831f18ea2554045849720d2187c2f482d31181125e6588ab1183605ec2c08bb5191a2d5490780050ff61fe4aaf930d11521eb407f90390bd216d4716431f85b206b4662834319460a345f68125176a0c7c49541ad930e32c41468bed024a2ed416c8ab116d206b460d817b12020b4c42f41ad96d208841a18ca305b22ac44c38cb10e8a04945da828d17da28b449483f525fa50e43098c7516aa022c27a8b232936082c4268847109e20d444987ad0ffe0b0c16085192e5a06b417683150ef9))) (q (ReplayFast.packedGroup 6 0x46ac0ce81a1055e0acc77b8f4b07c24eb205ac0031eb603a4732803f011a3d8428a85b122ce21fc44587c30481000e2d8808d1ec2000c05b85450a863d747af84cd0b923b5c26780b51e2104ee9198f4a816b37bc05a87b50f761f8c404890d21ba4f7c07b93c91ded02d66f7917d170e39940758fd280071e5400140938b62002486e925f1ded000e7888f59012637bc077800304e9024e0e480031cca01f42d8800901a6017401996f526121ed43dd87e31112202417a841321be4f7c0a68ef7033a3b5c1f491b6800702347b080d301d203ac6f78f511e2211340e4909b2dea000c29d4009811a3d8405a8f5d0a8a0a4473280091bde3c440758f51012604ec9848b87000616ec29dc05d039258fc29d413b8522399478880eb1ea2024c06987bb10121e541ef8f58816b02d47ad80091bde0a447328f11011a3d840758f51012613347b38fd30e3246443de8843027502d60048def05223994788808d1ec203ac7a88093016a11dc3dd87bf1012228c3148f5f0cda02dca2b85e5889a16ea148c2911e2113ce2a18f5e852300246f78033012602347b093090f6e1eec3df87c31012228c86f8ef709e63d6c2f2850d0a220a422f2c08d1ec2034c05f92b7011e159475c85430bc913ce0048def00664c243df88a30f6e1f0c0468f61012602fc28a915b0c524adc30041e98c823ae2004c093011a3d8406980bf01d2399478880091eb614540f4819d034a068475c8ef70c8223447af85e10a861a649bd41e981d239940468f6100123d6c28a8f1101a6456c3e387cb1012228c2b280b72db9002600484cf1eb900260748e6500fa3c440778f511ec6024c0468f6101a613cc7ad80090a1a14447af84732e0a0f042f08ef7034207140f4914302fe3ae407ec0fd0c0d07a62a280630fee1f9c3f688a30176200c8ce831103d100260468f610a8a3c440748e651ec6024ca08889d1136428c44587c3256e3ae41208009096a16dc303c1611dad09060748e651e224adc75c80d3017e023c120819d0b4706842f0853191a23bda279cf1101d239940468f610a2a504444e90a310ee5a8cb4a8ed702c23ae223fcef705235c247af424181a602fc95b808f1b82180209dc9210b7502d678880e91bde02347b08f5d0a8a018c06980c3018200e48e480710d2a1ed43dc88710f2a1c4c7ac86dd03925dc48bc8f4b0de63d7a049cf65016a3d7409d8e651e2201f4031808d1ec2151c06981cb01261df405990a511322dcc2b28def0a2a03bc7ad8f510e32136c7b34093811a3d842a382911bde03bc7a882f105da3d647a5847f113a226c851888b0f86024c7af846d0a225a7c4f084f70b7a3bdc2f08ed707ce418a049c08d1ec2034c06086f309e6036478e81f723ee090415783e70cd2024a279c50d0a2a4dcc2398f5a88ff02347b080d31aaa1594c10850d0a223d9c23f8f5e8523072c0468f610a8e034c0618b73113a23342b2850d0a2214547af8f5b0df24c6a13bc5e1263504ee05a8f5d1eca13cc7af846d1e2203ac7a880e91bde018c0468f611eca151c06982771eb604ec28680970a6215949b7889b05e20bb44458f591e965934b838ef684ef151c01c86290a1e427c44e889b26de09dc135887711160bb4245847522f104ee7af846d1e22072c0758f5100c602347b0854701a604ec7a592ff214612d411dc5b31ec504ee0288f5f1e2203ac7a880e9011a3d84060823b05220b340fb92db23ee4ec43439543092604ea148cdef04d25b6c78e423b8396018c0468f610a8e034c3da87bb0f7e08ec40488a3052215a2279cf11039603ac7a88063011a3d842a380d309e61ed43df87b910fa228c97f85a30aca3d2c233850d26e513ce78881cb01d63d44031808d1ec2151c0698d5509e61594c10850d1ece11fc7a592ff0c0e428c2d1447fa6e611fc8ec46079e2203a480f8dee8b4702347b080eb1ea2151c06985650a1a40cc78881cb01d237bc06180bf1aaa12d448185b10b7a1a5476b91d91e96465446786270bc25814281874100561d940af44f39e2203a46f7808d1ec2034c34e80eb1ea2030c6aa82f105da3d647a586f309e614143c8931489e703ac7a882ed1e9603a46f7808d0b463d8205ac08d1ec23d942a3860709e63d7c23c80b51cca03a40758def1ea20bb43368f4b113a4dcc3dc85a3813214948608f5b04d2080205acf650c0e13cc7af808d1ec2151c05a87c50f961ee4451866d1ea203bc2d140b59eca181c2798f5f08f202d46f780ef1ea23c441768f4b26e61bcc286900901b24adc3078f1d1d725cd40fb96ac816b13cc7af80b5011a3d842a380d322fa1ed43df88c91146159428685d50df31784313466983423bda279c08d1ec2151c334889d11361ee443b888b0f8613cc7a880eb01de168c73244f3811a3d8417882ed1eb23d2c37c8e6509e63d6c266872b0bc7133c6f744f3a6f6456c2f085e3033a13cc77b472ba1e63ba237cc0e91bde1be48c88f668df302347b086b9099a3d6c01c850f040211ac8bc848b04d611d2334c08d1ec2034c2b285110a1e39947ad80eb0cd23d42303c08d1ec23d942a386071cca03a40758def1ea21be4c10866d1ece3d7c26686291eb51be66f78f11011a3d84069869c8cdb02347b080d30aca1434336469d80ba227444c87b90166000c038466d8baa02347b08d5530423d9c3519033278a) (q (ReplayFast.packedGroup 6 0x40477b8d55099e37bc8be80fd8f6a1f8c86e85b12345029e6aa90f0812700640e9977f21da249200cd56904723d6c0498e651e2206bc77b81c5033a00646f78039009b037489a81e68033134c7ae857304723d6c2348f6300c6024c7328f11035e3bdc0e2807f036e01340ce80011aaa029c19f852f05aa4a147ee8f1d1e963d9402181f122a221fc07e8018867f0abc6aa8f5101c6079c40390a3101e45447b2877b1fba3c74168804309ba3d2c7b38ea903e2452a11cc0931cca3c440d78ef7038a0674ab484cb04720b3626c8dee847303740f3880710121ee411c91771e3908e688b852d1aaa1a84166877b1ea23d2c0b791948207143429284f30ac9024e0ce80931eb60cfc6f78f1102063d8411ac0d522fa08e43dd8f651012273a081c1031dee3c4419f8def01aa0674000917d0f6e1eec3e1880903ce5a6c0e48f651eb2154c11a8a371e9643247a841039e220cfc6f7810321bd0d862f09614867f0cfcab44241838e38642db824110050cfe04982b389b23d6a049c33f01263d8a081cb73100d024e0498ed70566040c1a0cef722fa1eec404833da1be3c42196c5d50b990ace0498ed7033a35540d88f110566143428a85131ec23d7c0b08def14b23d947ee85fd0dd65432159c03f067a040a049c0930b6e3d7401f819d0566023c1a087c68567051428a82ad1ec1024e83d803f033a0d8444187c70566456c0478f5d1ec214342898f5f0baa17840498ef7039a0cb2049c19d26223d947888a5901250d860ce83419012386478842b388d200fcb5184b9096a5a7c7b08695016e3d7c7889169055e039c7a882b323b23d2a19fc0d71e210cf68be80d523090c6e61f86bf18790c4617580d0855b134c0b842a59bde01d48be8fd310da428473242918a223992120c87d0fc612d400a814884730394019917d0f6e1eec3e18809011e49d486f850d08fd080e036817083d721b4299823883d33ff48b341d38002143428a813b91423992081c1611bdd02d629b90d70f55024e2698dee81235e9c2ed408daf3e45f2004c0db0ace023a001c5151c4100060488e6501d237bc02e80eb1ea200047b28f11039602347b080030a8e002406980bf016a3d2c04982af059a09a45c386af0f6a1eec3df8f591012228c1f281eb12463bdc18890e0816b01740e5854701020bb48ca92ff0efa20243dc81eb06362e1a049c0911cca03a46f7805d01d63d440008f651e22072c0468f610a8e002439e87390e7e034c0608d5504060a9491983e31dee3d6403f85c6812300047b28f11039602347b0854701a602442b2889f1012079c0498eb91e22000c05f819d034214c2048c08d1ec214540488f5a812702347b080011eca3c442a380d30076069401e8f5b012255540474091800602347b080c30a1a144498d8f5e800f432c8d540038bc2001c0018ef7012239940d08f1081230004004873f0bc2000c301860f0f161e1c9d786091dee001c0ce8f11033e3ae4081804d2ea25f6c1b0833f1f6e0d0428082ac8007001c0ce808d1ec200047b28547001202fc086936903263d641f481d71e96000c73280e901d637bc7a88f11232a1134404945680070024003819d26d23d6408680bf03260fa47a580011eca075c0468f610a8e034c0018f5101de37bc02e8b732ee1000e0048007033a4da47ac80011eca075c0698f110006455a003c0071e2100f628a955522b5001e0008f650396034c0f3800380023d940e5808d1ec2151c85a40018012023406980031e2207a40008f5b007a37bc23b87bb1012079c0008f5b011a00f46f784770f76202400480031e2207a406980071cca03ac7a885e503d5001e0008f5b011a00f46f784770f6a21c40038f1100123d8405f81a103a63bdc7af810d032a17849bd403d800e00047888009017e03a4732803d0342069477b8eb9021a46cc0ca8047244e050a003c0011eb600240018f1103d202347b080d3033a001c0ce80011eb600240018f1103d202340698def22be11da01ec0011eb600240018f1103d202347b080d3000f03bc0748f511cca456c3e388090f2a16ba000c13b1bde03a473280ef1ea200240018f1103d202347b080d3017e00f40ce81a103a63bdc7af80932f86150c04883cd07d2000400392971e9500f609d8def01d2399400480031e2207a40468f612dba202c45180b5007a11c42398f5d1ebe1444a0840b5811a3d847888009000607a4b6e88050f8604ec6f780e91cca03bc7a880d322d2023c05a851108e63d7a0f4c1c9038e3d641c88ed6807b03a473280090e721cfc6aa803d00763c7475c8103220d04ee036813b02e1074e0d281e8829b44cc77b413b80da05cc0048003017e04240af833d068e0e447ac8f11011a3d8402a93131ea63d7c04185430276067424897d8827707240468f6122c25b7429d88071ea22dcc0758e64816b002406082af056e0acc78e8f4b03f2015c77382a48127002439e87390e7e03046aa82af056604ea001c009011a3d842d880031eb602d46f7977f0f6a1eec3df887d0fc6202445191671eba172476b809321ba3d6477b81d3021a3c449ef8629033a4d4c7af40b580063d6c2d8800901a602fc07780e9016a3d447328f111eba17247b18ed7038e15d475c8047029a1f143e387e5116e202486e85d91c323bdc2cb819d23664f9a0a6c0090e7202347b08d5522b6) (ReplayFast.packedGroup 6 0x3ae401d808f0f96228c0e9d4111e21073600c8eb900763d847af851101b6023c3e588a3108100566f78f111ec208d4001cf611eb6006475c8f6322b61f143ee80db0b32452400a80028013151400c8eb9007600242888f5f0a1a036c8ce889f1012079c86f81cb1dee0f047b2417780323ae40cf80fb1ec605dc8a482b31bdd068e0e28001212e068617f830b1ea205547ac417780323ae40e296dd1ec203745028f5b1fb617848994161803205b20aac0e3222103fe07f8f108203052c7a840ff80fa153403180191d7200040e580d7034a453c0f382eb100e425c3f281d91dae16f4b0840fd80323ae401d807d0a9a018c07d81d103463c4406b90df22d2453c40282af05d61fbc0bf817d0bc20f341428fd90c1a3d2a05ac0191d7203ec2a685b3119617847ed8f5b011b4544a859148808f011c26780471ec237bc07080191d7200d400084cd00e23d9c3bf87bb0f7e2024451808d012615048a280d10e12032417f8f671ea23f4c38c8b2881270004c1082e31ea10236327805580323ae40f081dd1dae3c4477b819f1c31011e00c8eb91eb63d840008f63008e3b5c07c8f110c9e071c52681a5033e399477b81dd23861942023d5690c9e3c447ad8f6300323ae42cc8173008e13547b3877f14962a6c36580c9224a2a5a023c1e100323ae400081a5033e399477b8045014a470cb4c80b48033000400c80551eb602347ae80471dae03fc07e8f6103a65bbc0b08def07c6024c73285470a86416cbed8f651ebe172423c9441283503f60468f5d00aa3d6c00c80fd09a613446f78039054903f63db8875011a3d7402a8f5b00320004269857309a237bc4508f670efe00e473280fd08ce11e42608f5f0a26401c24540fd811a3d742688f670efe15cc26980471dae03fc02a8f5b0032355407e873f0e721cf48208f1d10da1a3c5238673163d03f60468f5d000200642b988a11cca1eec4048551008e3b5c78890df1dee46dc07e85c9097e463c3b4814081fb011c76b80ff03b25cec3254047811a3d7402a8f5b0032000402381011dee05546f7803901fa3d8426882a50f7620242b988a11e22437c73240fd82aa37bc02381011dee02347ae80551eb6355407e977e82ab011c0468f5d1aaa468c1d7808d0277134c7ae4047828a02347ae801902763bdc0e682031bde011c0aa814309a65bba0aacf11011a3d7402a8f5b0032000426984d51ec23d9c0e980e502aa399401f81a122d5055602384d50efe134c82d88a111aa100c30a80b52e3e11e42d59408827704ec0a2808d1eba0ab4327413b828a017c0468f5d00aa3d6c00c80010aba07749a988d101a23d7c2f082eb01063c440b881c709a63d842a180e52a81041601c9308811b01547b18019011a165c30985a7020a04ec76b85b72df222cc43e87e308fa5a7c86e8f650c423d7a09dc08d00aa489c2cb8f5b00320004a0e8f111dee05846f7803901ba01c43db87bb10ea20240bb90df0a1a04ea046c019000202340aa8e6520b6075476b80ff079e5f6a0eac08d000200640aa8e6520b61c0430a8f6300aa3d6c2db85731ec214d40f48ef702024d4c3274155811a08142b98f60811b3d8c02a8f5b003200044508e6503aa3d7c28981551dae05846f790e922fa02343da85b310e23d946e08f1103c2168a0aac1d51ebe152400080191142399402a8f5b0a2600fc2348f630b6e45c4881887f1106178443a86a71172122c86e85dd1dee06cc08088d102aa06620eac0010032228473284b11ec608e476b85b703aa05bc78882412eae3bda120d20921bd08e67b180551eb600640b08def22fa1ed443e91511eca5a641a041d5800200644508e65040a3d847b180551eb616dc8b88883110e1a9c45c88cf0f7e43742ee917d1dee291c6f7810126a613747788f651ece075431280c90bc244941b18198840b3d8c02a8f5b003215140e980db012615946f7889d02c2428cb518ed680ab081430a860b00aa3d7412096151ebd015610286150b4a1e2c3c38055003211c411c84af2fb2133419f95ec8483006400082051d9239943058f630a9211b41488def02c23b5c2db8f11096a071c06b8241110614e40d086a710123bdcbf2935d11a2104c0ed8f588523152400c8001040a3b247328f6322fa02343df85b311463d9414886471ec108167b1801900020f847ae806312c23d8488e8e6500fa0cf47af854907ca37bc8be80d5011a1ed43dd85b10b6616dc4048f651dae154c0f08f112836437c77b922b01a210dc17582051eb10f964b084d91ec10cf64b08f6109b237bc239851f2de2006488e8e6507c23d7402a8f6322fa1ed43dd87e3101222e419e8597095e135c9e6833f01fe040476b8ef70b6e437219fca2902850cf67b180192df2176476b85b301fe0cf47b2429181c20cfc148856487c3178c1f084cb1ec10f861f08e65047211c48be87bf11460f8c28685111ebe155c2ea945107ca158c00084cd1ece60847a882ff2b6a03421f2c0010a8e3d9431686310e1213221f1d17d0f7e228c3dd880901aa00642b285470a863d947af833da6a60cf477b43e18032447432842398032000407f81011dae3bdc02f807f039a08e473288a1223a07ac7b0433f803244747b080011142038408141eb8a4a3d7c2a18001099e13346f78f6701c2040c44e88990f72222403b82eb03d6382a11cc0ff1dae)))) (q (q (ReplayFast.packedGroup 6 0x1224339850d06623c7201dc05d01ba417408240119eca000451e400380323ae40d28002801b15149c585bd304a1faa004c009011a00342678f5a801b011c0ce808d08f2155c0068ef700223d940e880191d7203ec01d8e651ec645243ec87ed02fe178428185211ec229347884047811a00ec7328009008a003477b8f6300323ae400080a50a4214947278f5b0b3202442ec85b1008d024600c8eb901f622d483680a72291023601d8e65001201140088f651ec6006475c80011eba16cc04680a50a1a14842928f611eb6459cbc79694811b00447b28f631eba16cc0b780191d72003477b80fb007639940ce808d1eb614941b088ca801300447b2800d1dee00ec7328f6309d637bc00480ff01be3d847a8852101260cc47ae8091033a02d2048c5b300323ae488e8a471eb6166404891508023006475c800d1dee03ec01d8e651ec602cc29085251ec23d6c0088def01c21f6c053c19f1e210046059803b1cca14947ad85211ec214347b180191d7200447ae969510ee22740e94011816600ec73280191d723d8c2928f5b0b32010429085290a1a00440068ef701f6029c78e80d722921f8426a887b1ece19cc24740d789aa006475c8f1d1ec63d6c2cc8e4f1ece1a4c3bf867319123014064817b20323202053c0b30076399406b8527014d035e00c8eb90076399405985251eb614847b08e4f0a1a003477b80fb000203f406b80a281fb006475c8f630b320104022804f1bde3c74bbf87b710ea41b4247812104262afa059c0191d7215640068ef7007639940598021008a140c6f785e122663c42059c0b31eb600ec7328001014a035e0ce8f1100323ae47b1800d1dee03ec8a487dd038a29347b0814d03c20582059c03b1cca00046aa92992f9e540c8f180af880e5722008c00d007639947b180191d72000405985f101ae02bc2cc801081af02cc2f8800d0076399400c8eb900020104008cf5b0a4a4a640089502815f0f3400c8eb9001a02bc77b40b3879a15640068ef7007639947b180191d724c747ad80410b3202be78880fb033e4dd40be400d80763994000800d1eca17f40ee80af033a4d4c0cb801d005604340518ff7147a4802057c0d71ec23d8c01d8e65001a3d942ac85fd263a3d6c00c8eb90b3201040578ed723ce3c42057c00d1eca00ec73296992c0e00ec732800d1eca5a6478881b50bfa418c2ac931d1eb6000406b8f611ec60114057850d01663fdc51e8a6a8167006475c85990082119c23c84891eba21dc44e9410815f00347b285fd0ab207740008f010a0d003606b8f61007639947b184eb00323ae407f81411e22072c05780e503ce201c3f296a71dae0764083800d1eb6149407e800101a205dc282400d81ca072c0f388070fba200c27580191d7200048a4800b001a03f418880b2828300ec73284eb01ae3d8407f80451ec6151c00c8eb90002067452b850d0a4a3d6c02085990316159444e90a30fca21dc45b91512d4e122424785df1eba3b5c23381b30aae46dc1458f530281062e06b8f6101ca3c4207fcdef01c2002206bc03b1cca13ac000852101ae3d9407f819d14ae37bc00480dd1e2103fe07f85ff000200ec73280d71eca14840c5960114ae44747888def14b23d6a0c5c0ff0bee006490b800100763994290854f1ec63ae484b818b014a4efc88e946f003a00847ad8a47032614142cc8a9b07f21bec8a9418b81fe000401d8e6501ae3d94290854f1ec613ac0c58f11039602bc28281771bde037400441778dba0bac0229647005e0abc14b81ed1e960a3ca7681a0815f006475c846708e611e47ad8f5d0b3216cc05740ff800200ec73280d71eca14842a78f6300323ae498e85d50a063d6c7ae846727d9035e2fe81dd1e0215aa01dcf6300323ae4042803b1e22035c0d280ff00063d940bb8ef70bfa3f6c7ad85990346535c76b41a38bfa5a6483183fb239505de78880ff1eca006475c81a500063d8c07d81c502c207840a687dd229205dc7ad88051fb61fbc4b1414d900e068a07fc4eb01fe006475c8f6301ae072c0d2800303ce13644038f5b2146454409d40ff9bde035400440939ec6006475c85212e3a175490b84cb09a2134c7ad8f67224a37bc2cc80df1ea20cc478e825b0ce62c22004cf631ebe006475c8def006a002403887b50f7621f445c80fd01263d6c2cc91510bb23d742d896d90d4613a207ec55b1ebd024e0048f611bde151c00c8eb9006a01c43df88a30aca143498d85e11bde3d8c7b080191d7200d403887b50fc65a9c76b808f0f7e228c464854701263d742d986228127024c317408f80323ae40ec814d1e2100262b98f6300323ae46f78035001201bc3da87bb10fa1f8c46488b92d4e3b5c0478f5b0b3245442ec85df1eba16c42ea84d10bc23d9c1ca924d1dee3b14788408f9ec63f6c2f0861f0002132c7ae816f0b6618940eb8015a25a3d62004cdef0012135c7e9886d09960cc47ae8e6501fe03f477b40099ec6006475c80351eb6446c2cc80710f6a1eec43e88b922a2177c7ae945109a23d9c89286cd145d000e00a8003099e3d847ae80031ec60734239800109b63d9c04785b30b6e3d9476b855903c2034417f8f510e320024788408f9ec20734001808f0a1a136c7b381d50e323d44b0a95b50c7d07567b08f5d0a8a3d8c06d8569113a22dc3b785dc811f3d847ae80db0032) (q (ReplayFast.packedGroup 6 0x562c00c804d0452018c137805f0796558433c89b30db650d47e788490ddd018e30a8617148d017e00c8bfb009a09bc1148f3b0db6406c388930b144655a486d80c6809b2aa400cc329026a08a43fa8b7f17f63cac1e580190d72013202ac69f155901363888c2d2ac2539413a86152b8900661948bfb045204d43fa8f2b07962dfca05971900322eec5948e1f103e0a043888c2d2ac24c2c0368a2329ca03d4309835f051a3aca00cc13506525c645fd8f2b07965ebcbb283730d2a387c00c881f210e0a043888c2d2ac24c2c3da806d1446539406980f50c2a01c401880aa8033387c4e2881f261e09f200ac3a529be2fea005c159002a002c315801102ae2b543b59685073e59241a3822700a605a200ac745002a196c00881f50d36002caec8de32b1900569ce801180222fbc349401191e2383c02c93cd002a01340d3801109422c3c7b98b05090a2c9c32c8b19003215fc9c084830c3e48da00ac015009b2fbc93d4041a20a4c6200ad3cd0016005470096d122c60c243898561285d00569e6801129c24852008c8f11c1e01649e6800b2c6a492c996974d0dfe12142528de30ca61cd432d81a705f60044042801505c25c0c87e801910da0ee417f836e80332c9c5829371111d00560428283058e38045938b0529d223e444a851b09d646bc9b840118dfe58d4925974d0cb60bec02c8735279a0154173943f05f20044594879d18ba2c02008cc5d0771002e00c8e0f279a004400584cf00f605940b385cf1dd61a34ba687870f12591c0e08eeb0e8a1d8c544927d0c86174c6f191130e7e3f3c18482068017006447880151be61a3c330865f0e6a1cf439d8011279a01e403d816502ce1744261800b0fa24f9406884411c45005600c86931be61e2434787350e7600449e6807b02ca130c7f0921508c1004647880110032010434987890d1e1cf41b48bfb0e6a1cec03c807b1022054c00a40418022006447884a5092601043c486ff00f65a045fd87891eaa2b4a020c4a5099e0064026868c8023006403c80110d261a34267804c802301e400c8e0f00b24f3447887890dfe591c02f862b034e010434788110e761cf439a865f02a6130c1b496bd0a0a134c7408ad100223cea020c8f10032017c31586ff0f1201e49e684cf09263b54092807b226e010202fc0191c1e1bfcb23878900f601e402c93cd11e21d14949805f09b2133c24980630ece2f7c1848e4b26320da42c58509011e145c046408fa2625192031c01900f2017c267807b00c65b44a1782450c85023609a8f2b1f0639e47c2851115a1018e0ae824e80bf1a3c6f98661049a093a02ad24b16350136775815312f100ee19b97ca803300ec03d84cf0032462451e85cf02ca3f7a00cc123007612742498019182a378c0fc8a29099e18ac478804d2a8649f4b0a404d80824de43ca942e80830ca45fd805b0796069c09a80011f121a5c7c0403ba24a1dc200cc7450032133c3418a888033048c89281530c5654d449d40158986484a008cb050d8631ea005c1dd022200ba000c0011e21000e0648b1e8003002c0088f6101ca00247af854b00323ae40008f5b008211ac2878565113a21dcb498f62800300ec7ae8011000639940058f61039600247af808300323ae400084cf1bde017402381eb002900ee00880031cca002c7b080e5039600247af800108da00ec7ad8f630b6625cc44190a31012227404996dc807700247af846d001600447b080e50a96143c2b2889d00be428c4b94015833a478a008cf6300123d7c04180111eb6002c2a581cb002a00ec6f780191d72166423584d31bb23d7200ac00b00aa00540268dee80bf08ec005404d89a608ec7ae4015815a0bac00c8eb900223d6c020800b009a01c43da80631eba11f476b801500be0402031c0191d7200042a88f632d4e3b5c068805f80123d7c0ec96b1011d015605680551bde006475c80111eb6010403887bb117249847b1405580123d7c0088f5b08d6002c00c8eb909a63d749f68f62802b00041788014809b1a9c3dd80ad00323ae40088f5b008201c2008c0110016072c00c8eb9059a011e01a804c8023006475c819d034a4474732400b80123d7c00585490a863d747b0801109963d6a008cf6500123d7c00585431ec23d8c00c8eb9002237bc01a93090f7620243db88750f6a209c05b85410002166423584890a1a144c27784ed1cca44cc77b81dd128e03440a58f4b03423d440ce924f28de3c72008c0091ebe002c2a48f5d0a860242005c0111eb207247b280091ebe020c00c8eb90002002c6f7803501ba4c2405387bb05ea202402a8946801700447ac8f650032000405a800b008e0bd4059894680173d8c0048f5f00323ae402f800b00c63b5c7ae80d71ec2133c7ad85990a1e023206bc063027502d67b2801901ca038c7b08f51029602ce0f0816c808f3d942b080111eb207247b180091ebe020c00c8eb9000222244018047033e3bdc0ee80d105fe455c7a84047839200247af80830f9e1f0c444880301663994852887702aa5b747a88f6109ba13647b380471eb502ce0e480191d72069400191d302aa07941578f51088e039a053c05d20ba4c22049c19d0206478a048c4d31ec102360048f5f08d6006475c8041091221cc43c88710fbe13dc08f85e1033a067ca0e8ef6808f00247af846b00323ae42cc8041091a) (ReplayFast.packedGroup 6 0xb1e4c38b170b022c8470b838f16390ace1568ae50eae06b456d8297149e2bfc09f8957163a19548268b2085634ff40898f26855b06b457f879b26962ca2152c11d0afe05ec7cd92ab2ffd0a2e950828a852f06b457f828f1fce0a5c57281ad03d255fc5898757130e2c5c2c08759054a2b6c3bc83350d720ab487d82b0855b06b414b81e90eb20a943bc86b915ca2b6c19a957f16261d5c4c38b170b020ab439f89bb05632c349fb904d12ae2c0c5908a0716390ab61fd85a0854b06b414b83c703d10a5e1e181ad15fe0a3e3cd8b28835b0a3c83d83c5051e41ec1d28adb035a2c34148c61705625312147ca03051d0a2e3bf934b05150a3e59489e315b602d40d68b0d20d2187cb7785530c26293c9fb8579148e0824b6196bf005a07dc9fd8aed216e211c4c392a50f5a2c5cb328b12835b06b4594828f143a2c4a147c1ad165215f41478a4f26962b9419a96cf07921d6c428877f1642385c36c8b1c851f06b459483c920f506b61478597162659540d68a4f2e2a0834457839510a25b3c57241ad8b2e595438f8617035a03243bb8915114e22fc59286170802261c58b90730ea2187c2b78b02851f3dcc58b828f2afe293a147c11d2af6462490c8aec835b0a3c59481ad163a1d1437b834925fa293c57683d3254a2c4a147d34b143a0f243bf828b8ca2192c26e941a835b0274b3381ad15da0cdc1a8826f1c1a1c1459042859fce0f1c56d9513163a551459086550eaa55fc7b99359149e2c5c09f8b0c850315fc963963a84eb2e3c5df8e0904c63da207fc3ff01fd096e24992ce84a710ec1a28a0d236a52da126c4f502f642ec426884711de1eb44428fc4819f197437b8021095a4fd4b31829325025d4c0678502848b5b440004241a9362ca211dcea52e5908e63cc8008846b027c1d48bf281c7038c376421f84220c4c70f89de840f2d0459c8b571c4a2972102c293003100f606d803c84070354935937c83d71e6cab641e9824a0f2a0f2c2ff27650766230845f061a0e9413e41a5975606945d341d586b63c3c04f8bc2834b06945cd41d387fe57220e6cdb7034d06d630a8bb8835b0a8c04e41a5ae5a2e4a0d1c30120b20b820d0c65b2522061cb3a41938eae04fa0bec09f164e05f45c9418f831e022cbc2418b86ce3bc20c3d61d0d1905fe1a2833a82fb0ea45f84177968e2de20b7c78b07d60fbc1a6973a811b027c04641619032307a0aec65f0d21056682b90d127a1055e0bd81ac829b10a4999414196562b2455c821315c504ee5348ab5155a29d4baa8a5082433ee49a8411f8fea3cea080c7850e660fc2073c61323f9031e5bb823715b5002600491588127230442f89968013031c004809301ce1c1432e86f7015a2e7c4c38ba90afe02d4a7380fd02025d4c5bb84eb25de10c430f85e71182245c9b285d71e5104061b98adb01ce024c0638bb329ce376c11b80fd069200245c189871752299c0bd80b5018e024c32e86f7015a2e7cba991e91f8613ac0cc91eb1d223bfc4608687122e3be42cc936481cf031c04986f700122e0c4c38ba90e8a0ffc22290212cce018c5338b771f6a05ec05a81010816039a080c00917060ce404983d710be1c1442b837f1765039e06383ff088a018c05a8fb50412024cb338b77015a2e7c382918908c22ecca738ba5061a08dc2eb827d218e4d92049c0b5172600245c189871752031c0568b9f22b2039c5bb810114ce05ec049885f11822404a798b371732040e1ff9438812700245c180e716ee0ce438f8b93015a2e7c4c38ba90afe031c476865901262eca080d15901922e4c0048b83130e031c3a2902103761bfc02c9659166e0aac34282871ef603eea88950d25e1039e8ac80c900122e0c0568b9f130e2ea42bf80c725de17cc30f8ba50bae4d9448a88bf0bd2179c0bd96590376299a004c0fb018e039c5c986ed016a3ed410d865d06420fe43b6870509362eccaef8b77046e00241e580ff8856312207dc0c701ce2e4c37b87452c421db407d83a5013e537c80240fda4ee016207dd159015a2e7c07d85d72af62e9207dca67166e039c5c98987018e02b407d821f2f3208242428681115620d48ac87d51732461cba440fba2b2039c5c980c7130e02b49b28915114e1a042428293041220c45338b370e8a0fd49c48b99004a0c344ba40e7a2b21b740648987018e1d141fa93892cb20fd40568b9f130e2ea42bf957b0856516c5d288c10bae245c48d936481c71974190821b04465edc280802e81af1214bcc40c7975e02dc06b8ba5015a2e7c2eb80c7122a229ca2993f71731031e3a780c70eed035e5d791590be629c2063c39514e24562056d159015a2ebca9e8a70815b456430980ad1732016432890692be61284b3c84812d86486c2a9857914ce2cdc82b90d10a064fec8b28b8317265964ae940b78eda027c5389004816b027c49e40b389425e62056d57d015a2ebc30c874703660e540598b930f362e546ea86c1166e2e0c143826f08e902ce0568baf0366186433c40ad8b82106425380ad052612540c340ad814e129c91340a78a16129c37e8619026e172c25480a3a88a028ca2482528127508436a870f130e024c3828635148a032428396591f51024e8b78705185a27a402d4091ae8e0cb2047d59d073102367f3812528cd017e2a286b0809b170cb79401980321e6400c95050032))) (q (ReplayFast.packedGroup 6 0x1f43c695b70c26286445e89fe80e701f404087490f021d1c3c28745133e27fc51280c5106e264200bc0bd128601f404083ff1cea1bec4ff80c510c601cc4e18665053a005cadb8749020233cc4cf81912fb60474683401793d6250c03f808300fa28648f588c71002483c4cf85bf002e194c32e8209144a121ca3f407387fe02f403f807d01020f344b683d907b6267c20583390e9226c4adb83bb232601ccaaf845d21420b1471a40c5817a250c03f808300fa1ffc462920f23d6267c50c87492b6d02f603f808308ee02f44f1899f018a28e473a95ab13fe1cbc15489c312da218c46291eb130e2862154cec70df60a7453b40c593c6267c23b82a9144a47d447d886512da0312154c2a9017b11dc4bf80bd147225ac23a807d0102082c15e882f05810af603f885b2ebe031621589c2817b25ac4bf8349144a01f4040820f07ba02f41d28a3f062a1b244e282bd133e20cc13880c511b627fc62789ea87bb0d24512808100fa25fc107830d057a20bc42d87ad1066236c23b82fd0816185c03f8083147e0cac36493b301d619dc978970d0e4a1c9c30f83dd0bde270c0c68a1888ef11d403f8083130e462450c8a0b0b0211dc4e18ea112d911de20084771bba26c223bca3f06a2185c200807d12d60b64372897f280a56b43998ae888eb278c4cf4471a02e25b2233c485010601f40408991144a51d425389ea827b16242c28587053604f4017442f84523ad2216c42d085d04b63b1924b0e16107c21f8795025a02444ea4453a0ca16741f7444596662e12221d0d905d110de7d48e8d0a223eaa14dc02d0df619ac14d841283f307e4017441986a60b9a209d6130de90d5e37d919e855b3f047a940118ece131c3a282ad0daa18ac32d8357001e0042201c1f5279d07e60fc81f7131a404a1f8c30127ba0b821f4c7430eb2114a1f2c55d231e1b5c48840c7818e2eca1f1cfb3274e09449a843e1a2263aba1abc58f0d890886108848706ae213442788dd04410f5eb20814c87ab2a64bee913a879f08dc1d4800087930c5401243c1890e548c2cf4291947a1182094c05b074a184c13896ef1b9604a409bc22907a504a602d920502260d1c104805b04e2028c064876d015b4d9448a904506b61e6417340a38252049413896ef20d20a442a983c107920e941e783d3015a08a405184a1245d02b61ea85791fc1028e1d283bf07a65bbc3098dcb240a04dc50f81f503ee41a4c0d857b130e08240b181130e9e187c2a9829104e208a40518799015a13ec1ad8579267a211c7f087ad0f460f5c6008c1d2e5a30421ebc3d715663e6c65943d78cb22fac6578c731db62d9a1eac3ff063e110c23043d3a7ee012a1e7c129024a0a4483486130e8e0fd497e83cf019605340ee8429088640b21e7c129024a09c4b77829120d2154c1e486131b96481409b83cf0e8e4bf44689335088653621e7c7470c264bf4913852b148e1a241148a99059e15e49fd43c9879204a4092829107fe119422190668793049409483c913ae4d14b7743c98252049414890692dde09c43098a6d283637243d584d90f1248bc39d8587288a1374523868b04510f06094812520d25bbc2a983c107fe0f241e783d3278203c47f0917f08c50f4e094812507820fd44c383c915860ffc1488271074a0f4c1a38c9b153e2e8c64a8b1118162d64105968687a704941e083ff02520a44b7786131b96481408983a507ea261c138822901461e646528ba518ce303464b824d15410f3e0948613268d0f2609481252dde4c2c9a243c18252184c9a3812520d25bbc2a98579053f3f842308ff322fd028e25485c1014504963b6812502521e6405693f70eda016c14f83cd21f6261c1e081130f321e6c02d809f286a30a4625824d28450f0688d848500b6027c064876d27ee54c414f83cd21f6291c1048e152a090a7e309956113660c82094d5b902520a7ca9e8ac2853f1e648d8412982521db43cc87732b724fdc523820913c6261c173829f18fa2a846528c67192e563c08e84f506b60934423969d18190a7e3b689e305ce261c9fb85d718c6320c6478581053e1944327878b0c3e3774b968bd9294a230214fcc8f0eda278c17396fd2662322c9a2865926862f62094c3c10c2e192c31c86512ca64d1c4c381292b724fdc23d907b29ca15e4025905700a623dc14f8a6e814718642e5850b094e1bf409b922701450f164f1822887830e9404f907b00b50ee64a28650876b1b1c0d34027804e3714135825f1d610e7e38b81ac87331e7457c438f8f3a2f2a1b7cbc118323c8453d43699726032495d4367813e21a45f04363866a42c21b0c65513f2084435f92c486bf1afc189820f07a90d1e94d8058851f03042208e671c450a1619a8948835b06b457f828f13c60a12094cfcd02510d06135882a82ab07240aa4015824a005219fc3a918810cf6708858286772b6493d4331a7a60ed2196c4a1090104f6203813c86431bbc7154311930e4c9a17dc66729510bd624b8e8a85d7027ca6e42e780122eea026c1e100990b8e3c48a16859b4a2494642c780fa37d209cc6fb02710ace12f883e856302fcb3842ad8fe237ca142c2ad035a2b9457f82b1050a2c4a158cadb130e2c5c1568ae5035a2bfc2d882b3161a184c9a3908305620ab45728757130e2c5c2c0935f066a211c42887a3058e1b4c58e86572b11) (q (ReplayFast.packedGroup 6 0x48043b087130aaa193a181ccb5156a307cb328ca6846b1d843ac81a70eca278c11a40f18ec21d640d3876513c606b45f980f1046b0f2cb6883ce81e31d643b28bf30ec2069c0d68237046a1d2c181840b0f2603c41b1430387fe1d643b081a70eca2fcc0d682370ec632a439a89e3130e32dc2c080231982377c37f8ab7046a184c1468c9325823894426848510461a2c34886b9074d081e3b08759034e261c3b2872d059e0c0c2c08347040e06b45f98b6d04165c3ca4d846118f6213418696ca840f1d943ac8761034e278c39a829906e22b1c5a086c3046e008c5b286f720ce0d3c10392c1090a21341d9c69110460e9e10481d886e31d943ac8761034e0d1c4f1872d0e6e0a641b88ae7062a082cb878bd7004a20cc425835b02264eec0bb43718eca1d643b081a7068e0b3c4f1872d0e720a6419a833f12922c7cb8786f712aa118424190672c820b14587800502ae23441f68aee868f29d45288a5d067e2ada181cbe1162a2d7419f8ca8859f32dc5f28b19067e2d82164c30501a10756a46817703a90b1659a8adc858313ec20c42bd834e2fa45738b791786084427f80b085732f845d383cf16290ad633f8058845708ac58c429993c64d341d28bfb08be118c25b83ff2c82052c328428b8296193205ac9e30f3202d2115c09f17ca0ea45d541bf813e2f0c5c283a915dd06de04f8b9b160a0ea45eb40fb81f60b9a0d8c3b10752571a0c8c19110b210920c8c09f06ce2b82096c5530fa5040620080cb085206140a681bd037e5abc943910c81f708d40d640f1a0d24fca071c197032a007422940c588561004513829d13ce02541f781dd1e0102f685b8721256902c635f945c81072e6c534808b1671011e5c98b9b14d22eac5c295eb1671005e00b879b008d0206071892680ff0a64596407d868a0ad41f98a111b6d011e05880831442278c4cc8047042206b2023c083002e01f40588a21013a278c4cc8395013e01fc0408047207628d415189be816302c400b80bd00fa012c1158083130e28544cc81bb127e03ec1a389fa817b02c43a28083130e01f403f8081041228544f180bd13320fd481d89be817b266437290672b5a27ec07d893e8163005c04f822b002e02c41d883ab129502c64a78017013e0edc4c040838f32005a03ec0170f322762023d2bb243a47d200bc047002e254c4f18047002e26140db89a301e225bc03e80812936082c8934047808e03c43ce897c808f01f40408083008e1ff441a89930359011e096807f00fa011c4ad920f13c6252a023c12d008e01fc03e89870361020e05880830412082c05e83c71cee1e2c1454083862606dc096804700fe01f404082b9106620dc42587ff0106483c1d9810106b6269c08992170189020e096831300fa020415c88370ffe20bc3d6804700fe020c4f18987131e47ac0d58191131506de9a580b0825b02c4023812d269624ca096c04701e224bc00b893713c624c44968101874e0cd403e80810626082c1e840fb80fe020c03e88bc81e302c44f189870e86011c03f80830dca03c43098fe7141e192c1d2861f01f6231c2f5898f1372064423840fb93c61b9407880b10e86184c5078987008e005c03f880110ca03ec080896d24224d2c4c0410180fe01f40d8893481e3261c023807f0106020408087fb0ffa1fe442588ef0f5a216c0db91eb0bda03c4392858112da27b44db879f025a1ba44fb41b78162278c4c38047002e24e44e5898f13de04749fe934b135504064f18101008e005c03f807d126e261490789c88203011c080879d127d040608089e300fe01f490780bc836306ac0c8c113018904063ce89fa81f726144b689b481e3278c4c540c58c265bbc88d93bb223a3f6c3258a11234d011e02380b1802e27743ce8a3e80e70a741f7843f1e01011e3a1801700fe020c0408617008e101cae680b121e20b440628f03035e101c1b88072818b5b7c3a18ee101cd02c63a196df1dc2185c05891232086031482195112a1a1922073c987293902c630b864b00fa020c05891a7080e57341678e5d059239ec15780e71d12469c0ee807d0106185c0ce80fb1cd2394c99286512bd244f413580f11b7903ee0ce808300fa0954af48e5281cf1d0c40d830324920f9c3af91088163101c30b81bf2dbe1d0c77080b1031a03ea058d6df016203162fe92368163509ca1e819a808f278c372957d0c2e5734ab4864b008e06c40ee80b102d613749af40b187f6041c83191812109011e30b864b209a067406281b72c8e445c90d801d004205ac02381e1210a46046764047816201fc0418e9b1dda011c6eb40c580fe01f40408e3523b2469a05ec79d1331005e501801680e71b94ae64017817a250c00b8a3900e627fc23a807f00fa483c3fe88ef146101ce05e8943018a25fc00b8a3900e628943a2810100fe020c03e80810c26039c97e899f13865d7c4308835112623bc23382c1208e1b9a062c073144a1d14080807f01060ffcadb8a190322231406285eb13fe0aa630f90688323005c51c88f9146101ce0808017147247d447c807312fe0ffc062831f13fd01ce8fa88fb107201cc4b5410193c61b92039c07d010216a200bc475017a250c00b897f00fe01f404083510dca01cc1fa89c312da2184431883511261ffc4c8920f144a27fc2338ead052501ce00b897f00e602f44a1807f0106) (ReplayFast.packedGroup 6 0x5b1409a40e18cb61b5403096390246010404f8f9905f60884271404180c21b5402093cc80c3005c36a809f0cb61d143b4869506e6130426386b30002440403081e50dee4f342069265030e0cec60a8a29220a43447d18e070342550c7bb80e10bf217fc179930f1f4e43ac78341e58492027c36a86b3284251447cf81e5094a131c26087690cb61d1488094632209092636a8feb013e002ca1094511f3e07947d1865b2dc21a2c7ca87890a1e2c145a98c7b062a3e246ee832883cb1acc36a94210cb619bc26984cb1c0e53ecb708f952e723a1c9aa81e51fa508ae08595e084431b5404f868904423e7c2ad8c5a84431b5434a96f711061a9c2c886d524a6378c0ffc09f06e603dc085810f1dbe422c78340418daa027c32d96390246381c12482fb28421d143b486f7224a1c1c0c3825b0b2201046f1920b021e1264ae5850308263c1c806836b1d82550c86982af24de3a1a005c6d5001607fc38280a283ff027c7d241b1890e084400882210e4e1ca433d942b0b3d064642d87ad02f618148fc414fa7a60fc2046c11d251e0d62008c3a5011a261c14c84350322053c04f967d03fe09440d894b1005a00a400f8307135a1ab400886a528ca2d3427384ae8323053c14c830713c60e947f3819117f506c64f1822b013e053c14c82510e0a2e4c1db83b10f021d0c3c2874517f60b9c00a81bf176210d415d8b390792068a0a7c1b1029e0a642198191886a2eda0a7c1b107520edc11589e303620a640a783b1013e0e945018191174222c483d857d09ba1944327860b0c3e0c7a12bca030db506c64f183b7075a08ac1d8934d172d053e1db83a50362099412e8375029e095c13a8f8b01de45fa12bc3a50362099412b83b706ea053c13d826313c647a2131c1b104ca09741db837704c63b741d2825706ea053c13d927f009208dc1d8809f30ce1d7422981a684c706c413283b7029e0ddc11b82630762027c17e83292c8253842258dd3307245b450183f3034d09ee754886d1e7a0bf482a414f874a0f9c1ff83a508ca0e943bf8325076e06c411b83b1029e069a0e2d1e902bd06c614c81b104f60e940368fd307ba3c546b2933b076e0ec41d6822b013e278c3bf842b038a06fc9418f4f0512583c11491e90cba550c89286f7030e1e4422b8ebd1282148c2fa899c851310ac9418f4f13c610d478a805d05aa3fcc1e38e6f0a822e4c14482c687bb0e941db83b1075a08ac3bf83dc83630e940d883e793c61dfc5fd41b193c606c46fb83a5140601ec22e8fdf07cd117611582e7076e0ec459c83151eae0cac17e829887cf0e941ff845f076e08ac501819107620f9c0d38755036237dc03d842b1fc206fc19c870b0f2a157c5c98f6d1ed619642dc910a88a753e426391db22e50f9e0d8845d1bed06c61db83e725c6114c4f181b108bb01ec0a74453876e0ec41d6822b07b90f9e1f3829887e7052ca7f43e7874a0edc115809f25c6278c0d8923d0cb653e445843dd93c62e5a0a7c14f05310ede4f1822b013e0e941db8b79140602321dbc23904570edc9a6822a87931c3c7f943a9874a3f7a1b3c45f078e1192115c3a9013e0bac1a883a5130e0a647ef8435086610ac115840b06ce288ca728bc30c9e29d419b85ac8787082c1e4431f805e0ec41d48a69053210ac20581bf088a4222167c63b0c9d00be4f1802f01662ea465b904d12ae32bc6558655162e08449a5895d17c502ce16789e317520d7418f842b07ea0f0c04e8be3195650e402c82092312325c1ec8aa528f2213c42888ad123a5c5464180b320ce4d9437b80a287b310ac4f1885507cd0f0e25e831f93c62ea41ae93f7063d0d7604f83ab17c50c7ea9e809d1956016418f8a93192d0c7e60889e31752082485b8851123a213c456831f26ca02ccbcc901519050c7e2d889e30146175c37b865d19060c7cb77975320ae512a167c79b189504e63a280fd056a016439e8735286642aa017c799059e0f641e183dd005e304c4f184bd2af62f9419a86bd154e08ac09c8c852d9e0474426884f11d222b41ae402f87860f6435e8337027232144f1802f04562a9cb30811d109a213c47488ad0ee20d7609c8c8513c600bc65a822b2ef61214a9e93f716322f9463582211eea32b48f981a68273278c115832d0c2632b499e81a72d222c62017c0c5182600bc65689e304564fdc09c40c5885603141ae41399cea3214635848725d62c62017c6fb07fe278c3a2865d0456114c149838d23aa121424984a50272321401783f315122a9ca5096671c4a2f92229c9e3045603fc6098209216e211c429884d10462c641ff966717ca1c140d384258d861066104837f046e102c0ec43f38df619c21eec3c307b90b3e16783c30f320f763ce8c4c859f0f641e183dd0f320b3a1f3c3f50692060430b94fd2e8231ba167d53d16322d845f282cf05b2069c388942118d6022ca728aa687bb278c3cc8b61163208ac65683150d92387c40f95f907ba2f9455597550e0a32d21eec9c505064904609833702f25a4465a8705034d0f6e186955287b30f0c4f1879917550f461fc841e8787278c1e1879d14062e321e1c79d14062bdc4ab8fe7209a31141e18c47042219544ae8bc8838b071c0e581c51db23db477f924d0c7a418a1e3c435064a3c021ddc2f515cd0e9e5c98211197d0dc64c38194852b1e3c39c9351052a))))) (q (q (q (ReplayFast.packedGroup 6 0x18d45a88dc70c9d02b6056801b013a040c382966701fe261c0178ddf00c60824309885507fe278c06783a515261d348b7864f28de15c47f0846106fa5d24b319799005649a40cc80e30f32376c0d68009048e0dbc42397110322055cac840e39c8a1e641448008819f006c1ff8366815b006c1ff808d8c7218ec7f9906080374fdc056809d0e8a261c4f1805902e2033c00d86f70cba5d4c4ce821903f62114b31401b811a184c9ac80ad019e027432581290ca218ecb19907d0f12506c0b684dd0035023604e898702e2033c02c820901c6030c0668a6f0aaa0ebc04640e382e2033c04e8059041202b43a2898713c6038c49d8365011a100430b8c6e81c72d4404e865b02e2033c02c80ad0e8a261c03e408d93c61c7c04640cf813a108421885f30016038c0b885f3130e02b404e874500b2033c1b2884513c6096a067c09d0be6002c218842102e20164056898713c6060475780cf02b10606309843113c60c2482b95e30e7e529c7a9407d93c647a41b2807d2ba105c604e8059015a10aca6a809d0e8a12f41fa898713c60f64abd863b059a402c809873f069a588ca5c97e6815b027439c93f700b2060405683f50856402c13a8c57003a0dc2056c181013a4fdc02c82090eca1d8c3a58737130e278c056801f004209ecb059663011902b604e93f700b21cd44c389e3015a1bdc82b80c9a1a2104a056c18113c61d9404e93f700b208243b087630e961cdc4c39331011a184cb77922f20fa04a426c8170811b028c3cc800909f602b4132835d075602345ec40ad8012028c064876d015a43548ee4181813a4fdc02c87610e8a261c20083490c2e56b41ec963126624c0c90d924325e21e4c0c04289a1aa29ea13dc09d27ee5e2c02c427593c643449b042478eda091a132c009075629ca12dd0572cc504de200904f012e48b49cc409d813a1af409b42578ada55a20cac4352c82060204ec09d130e278c9fb8a47078a39d414d822d00f21c14549825707a902760ca809d084210c4071d2152d7102760ca80e3013a4fdc12d8dc7075d06560718195086202745a893f704b7032412d41959b6e18ec09b94650e1e0ac209bc9e305ea04da071c26508560fd44c3827529b209ec07181950052409213dc26507ad09d6a6f83a504ca278c3ea83f684cb09741fa842b083e261c13d8a4704ca1ce413a936084f70fd4215841f130e21ac1324275a9fa4cd2132d11318b9096e4f180a3077a096a131c2ff2cad096e523820904b50976387842b14a61c8a12dc9e30eda4d9448a8799208a091a124cff3064a18ec75142478582002211cd0452cc108c65bc823715b908ae2c08190844f089c61f879d1941089e50181a70f323282093d7972696561461c89572f2e049c8268c32824f30c40938bc5186e278c5c48af302ab0cd4b48412780222bca020c1c905e2055440480408037591409386610d16006c34641ffa7d6456203ed05723d21652007c7450cb61da41a287410e0a10ec38891f700f9002e110865b03ca2454822809f00160ad4104835b022654c2005c1ff0cb60ad400586d504420d443b48227068a494c82b91e90b2a003c1189011031a08aa118c7452a860de4a43422b868a30d4808400f84420d440ff865b056a002c8f494210daa1e6c11383bf068a494c2bd81e5122a229c1ca878907f64b3ca3d84851bc60bec93287050146003c2cd84371845089e04f81e5122a411410483bf044742dc37741ff8e0a028c36a86ff0cb65b84242825b056a07fcb47879b0442027c0f28915208a082485b800b0e8a229c88296490af6043c1df859b16f62fd2110c9e3047107fe111939f00b1079611081ff03ca1e6c3cc8395013e278c3b29365130e0024625812526b255fcac282a5284508862f99667072a027c38f87770146275c1df843125de12dcb5c870d146619420ffc4bd072a027c9b28a13024b56e4541812483cb1e6c3cc953d17f9068619f8b0e81c329f40bc8a5081771d1454a4017802e5f82030c0172101013e00b96aa808f005c3eb4041802e02ea01fc0172149003e2ad90570a09002e32d866f0ed21a5404f837328421b5400583950082003cb70868b224a1e24a64804705565b1402780012652514409a82d71efe3dbc7c1930f08d6205440e887510de1b447e984d32c8e3a0473c803f0915013e32d86d5001e1a2c3c4800b2d8a278c02096e1224a011c15594c9072a5084337809f048e048c82b813505ae089c7bf8f6f1bf2013cb078e7900c23e0c387850480c3144c9aa8abd18f231ec0bc8c02808f196c36a800f0d165b848928789295d003e249800b094a3d4c3b487450cb61b5400782fb00821d4c9298689045657d2007c4c50ed21d1432d80410ea6124c2528f5324a608ac007839b061652240ef83fc80831b5432d87450ed237cc93d87a12e9a4f3424987891ea6441402084cf0456378c12389f1073652bc11840419be6124c3a2865b0f42441436a876905f6378c08595cb02d9002e36a94210cb61d143b4809f0016018417d963900820384a648df324f61e843d886cf2e9a124c3c4901d1bc63d4c882810f2b960b8c2c9900f1d8202ac56b80472c4a2b12070c09f0daa01847cc869501c21554020942100160684a688f9f2dee220c35384a50926196c17d87451bc607fc88241a18cb658e404f96e10d1658bc3c4877f1f12) (q (ReplayFast.packedGroup 6 0x2b44c387650ec21d8c3ac874b13c6069c64c8b9b01e2024c067808f13c62e6c5d88b791c52281c4708339104a2e14a6f9335074a0c341188add0fea09f2067c75913c61d840d38bb10eca2de43a580cf011e2e1419c8a06812703c49fb89e30eb202dc4c38bab0ec62e9c3b28b790ec2069c01d80ad0e961cd439c86f706920b9c534811f053602041ff824f170a11141188add06720044049882110ae0e0421281450486475477d955f02d5047e3ac80b713c64fdc078803b0692020c4aa89e30eb22ce417387650ec2069c6ed823115ba0c5473182ff06561e3c8b740f1816e1d643b0876502c1038e00d80b713c6456205bc0b72afa047a06bc7990fe502de06b80e3003600ec3b2872d016e56c40d99504816f035c071801b13c61d943b095050f321e6cac58645016e3c8c62c40d781c6006c01d80ad130e278c3ac87650ec61d2c39686f700b2082408f962102761e6437780f12b1e1fcc2cd80d721a904ee071801b0ec656e208fc0e3003602b44c389e30eb21d943b18103a8461e643cd95b90c8a04743f992b1189503c6457885128f21912071c03b01c603c414989f3279903c64c3802f023e00ec07186f70eb21d8c64c8761034e02b43b287350e72278c0ac9125030e1214ba490d10206215404080f102761e44361829915ce38945284159930e00bc3ac811f0076038c37b87650ec61cb439c89e30d725eccad687910f1e04ec04083ed13ce3f0c8688207249a01241e5816882771e4414c872d0076038c37b95ad04121d643b081a7015a278c3b281d5109a208c09d8aef178608dc0ec83208277211c429884d10461cb437b95ad0eb21d840d3876502ae29d452884190469047e07194390f1e5ca2081c2cb21a1038e3ac876501c6279407180ad130e00bc3ac876319321d840d3803b0eca1d2c39689e302061854bf6970e82070cd4abc940b0caa281c24386bb0502047cad8828c81c7261c01787590ec632643b081a7007602b43b2874b0e5a4fdcb8f80e3066a040c0118a071609040eb8f86db034e261c6608b1f046e0cfc5b2829b018a56c41278c17155a05ec08e8eff2abe3aea071c7590ec6261c64c8761034e00ec05687650e72278c5f48ae717ae195400887a9057a2d1c9b09335054249ca01dc76102064cc43ac876500b600ec09d81a701c6261c3b18c99015a1ce49fb888d0af215c40ac93610f9a4cd20acc1a7130e278c2bc857114463f8414c82bd2922211cb67834314de0d1a09dc75913c60b9c3ac876500b6278c5c9803b17621d840d3898717561aec9fb813a82071d9402d803b130e1d643b18c990ec202b44f1874b0e5a0564081976482772e7490f8b9a820713f402d81a701c6261c35d8171066a524483590a7108e121c10997170276040c63c413b80b6278c770813a82e3016c6d941598eb21d9402d8761034e00ec07189870ec63264056874b0e5a278c0ac8615030206643808a0f1f924a7408e8193005e05c401194931601064e5f48c9f195a064c62a4199930e1d643b1876500b6326401d8761034e038c08f818180b605864f1816082b31d643b2805b0ec2278c0ac8161834e0f2c5fd8231048905663b2805b0eb2261c3b081a70076038c3b18cc917e632a465b97b918f504ee5fd96cf155a2dbc09d411f99822fcc6548c6129022db202dc01b00b500ee3ac8761034e00ec66486590eb2261c3b189e305ce1d840d38c990eca2fcca488847023e09045b6411f93c61d64173885501e100ee3ac89e30076047c0ac8161167221acbb24161a8721d643b1898719321d840d3876513c605845f28b4110aa21ac94e83f9168e05c65e98bfb20922f0a0b0c6590e960cd448288ef25c213ac85541598eca1d644f18bcf17262dac4358235164d047e3ac811f2b021d643b1811f130e02b43b28bcf13c62e4c01d8b6b10aa2ad45ad86ff19321d840d3874b0e6a0ffc593817d0d8608dc71296cf06c61214426840b0765047e3ac89870ec632643b081a713c61d943a5811f16f22eac5cd8bcd15b9047e32c8987023e0cd4483890511ca23bc7ba937125c1047e4c38be5023e2f5a081c659066a241447792e10f3a40c201dc9870eb21d8c64c8761034e278c3b2874b0e7200ec5bc8bab172619640818b9b09ea39449c88175170a402cbb241038cb2261c4f194390f3a2e5c0dd83f514d211145ee8b848077261c3ac876319321d840d387650e96040c5e78be5023e2f5ca1c8db30eb21d840d386590eca06ec1fa8a7500762f0a08fc659257213d447a88f911da23143ce833717a6516c5e14103930e1d643b18c990ec2069c3a58739067e0cd49fb8b270cb224143ce88ef29d24b844a6828320624d840b040ad93c61d643b28761015a03fc0d38ba117b6324c0d08b56815b03fc08f88550dfe261c3b287610ec61d6439a89e3034e32646428ba117b6324c54d8159020631945878011015a2f346048c910322211ca4682090d1a27cc14941598eb255aa094c79d024d047e4c389e30eb21d943b0876301fe069c64c8ba117b632240118b0e81ff006cac240cf8e72033a071c6550cb232fa067c791240102b611a842b052902761e583ce811b2aec12740638452047a00dc063019e02b404e801b07fe1d94218800b04c63aba031c01b07fe023432780ad013a006c6ef806304360ffc37f85790ae2260c83c40cf815a) (ReplayFast.packedGroup 6 0x4e08f80d702721acc01c81630d2a1d1406f827923221ed43dd87bd210e2024421813b029204bc06f80e30f0a1e041728d6d1aa2346c69680ed2f224e0c0e380131ad618dc51e85b51add052615782ed10260c7422a8d2a8277037c0b180530e8a1d1c3a4821d045e062c0f6819d2f22346470c8d2a80731a540718ccd1a12342c6828039024a0dcc3a287430e9208a41e582af088e0aca09cc6b909c9041634b81a681ef1a54b8f40d7823e038c3c187450f0a1e0408284d12f0e33ac6c08daf0072035c28e973f1aca20f43da87b70f7a1f0c42180e31b021d14b9f8d6505de097c06f874901ee111c583831c81ef1f8c0718d8102c634943a2973f1aca34dc484837304be037c9c18d91038e1d1c09c814921ba03dc693818b035e49240ce8cff219235c209cc5b50f2a36c206bc10509a236bc31985b1023e1d143a480d7153244ea06bc0e309a236bc31985b12f0e16640898ceb1b02037c01c869502721f6c0b580e31b0204ec92680d71a6d04e607c80351a49041609c810509c90516ab98228820b04140a2811f02d61d143a4822901c61e0c39687330f0a1d0c3c0973f23be110c076864b147a0e8cbb941058e861d1408f86db0d2a1d2411482af01c61e0c3c28781020a5cfc8ef81631a32110c68e8d15056603b4325844d147a347a082c7430e8a047c36d86950e9208a415780e30f0a1e040828d0b1a02342401c81590796111c23082b3034634120acc0e31a120dcc1c581251a0904163a18745023e1b6c34a816b006b00d43a2874927b208a4071815906e60e2c0828d59024a35da0acc2af01c61e143a187810e920f2c0ac844708c216c40d186331ac20acc6bf4105806a038c1b9838b020a35840928d7e820b0e2c1b980350e8a1d2411482af01c6166409d8d2f1aa604143da87b7210e1f0c98791d31ace434c67a415981c61e143a187490796619c230413b8e8e0dcc1df838b071204940938d57089a34aa09cc11f01c61d143a187470e9233646708cdf19d611a49ec86db19ce1a5409c8ccf02c633342cc86330b6216cc67481e102be0efc1c48cd32fee049a09cc7450e924f6411480e30f0a1d1c3c085b70c6612e4666888323be062c353844321ba06bc668411f8206047c6c1812980ae038c3a287850e8e1e043a4822915324744257852d0885047e07187450e861d2454c81031ae6336c01c811f1b161b6c26886951b0a4f5c000825f107a551c3da8549210e361c4098d690ae64dca092c25f05de60c441e411f81c635cc13c839e82071d243a18bfb01c6517a07fc039006e350a072c7470147002405140179a4634d46d48d611b1e3674688837b01ca0bdc2a2801681e31adcb8f40e385fe1e0ca8d40d7833e349a02ac7450e86015205bc7450e864c1a059c2132f05011e4438046815b1d0c3a286da81471d143a1874918ed025e3a38008812b00243fa4093a8aa4c2c3b282528123321c0948009191200ec911407d8696525a039c3fb012a01cc0c28f00801300ec048807d080e02b404980a301660024399930b013e185c4c3951b1d561104184828f1b12116ca9b4009812201f44f18407015a02cc0f28915117e229c04980a326160e5404f80970c2e261c01d8ee12a363aac981864b08820c2404d861f08b61e641dc90730e3e00249458c068167185cab040ad81220a9c02d40a3aafe028a049c49b2616261c9828e6680fb01f4abf809080fb024c02d8987007602b43cc80b30e8a197403e8987027102ce07f801b012602cca8240ad812603fc05687990167006c3b689e300121fccaae93f70f36562c3228c292a4e4ab419340ad8122024c02d80ad01331d1437b9620812702440f28915117e024c509945507f652dc30f81750f32025c2f490290afe31f204bc9870f3202ca049c01b13c645643cc801b0126025c0f28915208a027c02c82090445025e9858091012e462431a84410ada4bc204bc01b0eda0c84049800b130e1c7c00d81e5122a4114489809f012200ec85d90b70226082425580970f3650d44b88918812f1d14733865d10ce15dc04b8f5325e255d40dc40938036278c0f28915072a027c0ff409181320e5405a801b13c60244a11958522b2049410640918132079448a8395016a02444f1801b0126284c204943903fd026604c81b30159026602d801b0126278c0489439081218544c3803b01fa127495296ff299e5472048c9e300361db406b8221148e082400d809103ca2454822835b01320474ac240998036508a048c09101fe278c00d89870eda040a048c05b01221c348c486350e1610fc8b780d08123026404980b70e1618d48c48a470412006c4c3803b0446214448e81e5219a077c95280911fda1e1cba940b78036016c0f289152b0a508c11c86ee8133261c4f1801b01320e543b681032b09026600d80e3122a56e49b2409393c6024c04f81e5122a02dc24d809900364564071ca470412411411140cfa16e0c8204cc9870126006c05b80cf1cce15dc04c81e5122a229c37d8fe9090a56e43cd812712e2166a067c79f0036278c04980b70936079448a9045013e291c104822322b102de04981e5122a41141ca809f00361db44f1958522b2508c10696610146284c19040938366024c056c01b2a09024e4f1801b00b61c146ed876d07961e643cd91590c8a06b41e78c588077038c9fb80b70076))) (q (ReplayFast.packedGroup 6 0x1d1c35280a28067004c01986a519d500ce00980330d4a3682019c03300261a5400180e30f0a1e043528dab09c6011c1748d4f2f1a00dc01c8da7221e43d2019c01301c61a946c040138006038c3c187450f0a1e043a480331afa00d40fa8047080608a46bb853f19ea004cab94035806a038c0198cd91a7a09cc0d6403581c600cc00187151af900ce35c8695000600cc01a87190d66366c2718043008f015cbf4404384f2038c54087450f0a1d0c3c087491a9200dc7268da32f1a33ec17482b71ce61fd201ac03304f206b2019c00319ca1c6407187830e8a1e143c08749035a09b466a81f52fd2100c11480570a7e332cab98cdf00270c0428a8395016d000e0718013006a1ae401984e5000633646738cd501aa09b40214003806a1ae401984e50026038c0018d7f1a7a35dc139867300871d143a187472e3e2c7c58484c72fa1000e01a80330026010c3a287430e8e037c13c806f0f6a421c001804f2e3e1a542b98047163e1e9458284871a865e4c6ac40478e861d243ba839500960f2c023404f806623cc03a40418d760ed2001c0130066010c06f803504f201bc3da90870d7213946a580031b4a0104479916323b21b741a08d6c8083004c6a580350e8a1d0c6b0971f0d2a5e4a001c0131a9600d40198d970ce609e435c84e50e8a1cbc3a1878109d64d5467e80ed0082032c44b800280831e0ca7140338996038c06b80ad006602cc06e8d2e8067004c01980350d72132cbb780ad01ae013c1848041006e00e406c87bb1012015202ec12d274101560ce80ed1a622bacb4d8d8d073a367a020c0df033a03b402e84cb061235142a48d29232201043dd8d4110120e74b4d8d4c806715cc05680d7002600d42658055016603dc6a28cef0066036207bc78101c61e1417487450e8e447c3a18749006e00e43db87c301b233dc15b9121033a5f64523834f1a1903663a2874301ee4392059c013006a038c3a287431af234f4139803701ee3932056c0d70026038c059850d0a3e14b46a38d7b015a33e2059c0d7002600d4265804f06121ae407180b301da5dbcbc6819d1a8e35ec01b80390f7620242aa80d103864f7c69940b38e8a1d1c88f80d7002600d407187850e861e043a482e901b25f6452380ff1a7a33d46848e97010602cc1a740ff8026291c3c080e30f0a0ba43a287430e9203fc3fa8cee81ff00d413c8013148e1d0c24140d980aa038c0ce80d91a8e35ec67c826d234a432c89040d98f061d143c2874708e63e740e040d78026132c02783090f061d143c2874701ae338c239978d0a3e3e740e080d881af00d40718cd90026335413684cb0aaa1ae43c180d701da5dbc88b80d1033a0abc669864b2bd2078c66e40d781ae132c670801319aa038c66c80350e8a1d0c66580d9033a44843e290a301ee5bda06cccd501c6336466582b70f021e1417487450e8e447c3a187492fb2291c1a78ccc81af132c670846d0a9215540098cd501c63364027850d0a5a332c06c87c50f82428c43896f709f21a5436e83090e25035666a867319bd01d6bb68034809f00d435c87450e5e1cb43a180f0808f038c13480011a7e5e4c6b9403984d64e8a01ac0350f0619d201ac0390d2a004c071804f006a34f466a8d4f1a8a35046a580df00ba135c17880431a86011c6a680750f6a21f484396f72786351c2db8d170d4a34e412f812510260dcc69d85730de6568a03ac0e324c634f2023c1d70a9a011c8a840358072038c01a8cd919d601d412a86a519ad01d601a8ceb09ae337c01c804f19c2038c66c80d70d2a1a9466b9793103a221c8a893c319d216dc667857901fd00d602780390d2a038c01b80351af2368413580df00de1ed484397930d4a356a01ac07509ae00d46c84075806e00e402780d70d2a038c27280751aee09ac06f806f0f6a421cbc986a51ab101d60718469023e01d412c812880eb00dc34a80e300ea1ed443e908701aa04a63528d52823f11a401b869504d6037c03787b510fa421c8a884b90b6e15e406a86a51ac6346407fc1e128c9035e34a80e31b5e339c6bf8d9d09ae00dc13580df1b2e01bc23487b510fa421c3528d6101ab07bc98f404f802613446758d4f006e038c6c080df04d601bc3dd880901c636046c8804f1a6d02b6135813101b1015607180df01aa33d201cc0e3015a360467580131a9e09ac06f8d910072010c3a287850e861d2469b846100de1ef442190e7055e0062027c0df07bd010e07f8cdf0086335201cc4cb09ae004c6a78d911b4200d6675803701c6360413582f10f061d143c287470f0234dc0e480350a92369cbc684730a3e33fc7ce81fd0a3900d667580e31b02037c02740138252015401c840b0026035c08f80e30f0a1d0c3a497730e861d14b8f86950e5a1ccc3a3839507461e9401a8cdf0b32339a02ac01301ae038c3c187450f0a1d0c3a387810e9207d4bf48229247a55cc18083950f4a0474b1880548073004c06b811f0e8a1d0c01c81392e3e1a5401a41398f0633740ef830b2a2904be071826704c2336201cc013022605aa009c0d70e8a1d0cb8f80d7023e038c3c181390d6600e40b1801319b234746978d5301ba099c9c186751ae9004e08f80d702721acc01c81630d2a1e0c0098ce719ae098433a8cd319ae333c071872d0e661e143a187470746337423097f906f6051c09385d717a5) (q (ReplayFast.packedGroup 6 0x8440088ec3044d035e113857f01ab008c9a58bc6811b261c017400380060232049c0030125032e00195b08173000c1c140af800602ba05bc00306c902ce001877a815b000c56540a380065722050c0032e1d025e0019128812b000cad64089800659aa040c003204101fe00182cc80ef000c7e4407580063f42037c003123d019600196e880bb000cb104055800643c2028c0031ffd013e0018fdc808f000c3a040438006074a01bc0030f1900d61a28080806700b420e4031882607dc20e401f8dee0cf200bc3f903f1004e00181b4801b000c1fc83450eca52d403f8740800f02ec002400380061e0c32540038006001c3c08785001a1d143a48229009247440b380e30886059407481230e5a1ccc51e83a300250036018809700061d143a187470e92007c006801709aa133c6a78d990b3223ac5d040178062025c08980070006038c3c187450f0a1d0c3c0874902ca01ecbef87f505d20b8432885730c960c1402e8a56801b007c04b80310226001c00180e30e8a1e143a187810e92352c6d784dd09aa136c6d48d9d1b2e1fd417482e101d205941828d351a46071c07c800d1b5a28f400b86a52b4d007e04b800701c61d143c287430f021d2435c8035006e35fc6a5803304da1fd41708301070e0efc00f8b00806f00d40188097000e000c02184d902ca18cc08997df006e364c2db8d20808700d435c84df00061e0cb7340358062025c00184d3099e00d402180e30e861d1c2cc8037192634f438c8d488087038c04b87430e8e1d246bb8d950e3255a414640378e8a1d0c3a385990ce6322201ac0e30e8a1d0c6bf8d4b1b52365c38c8673198100ce6b08daf0e5e1cb43a18d9d0d6e0412018c0032f52025c003800301c61e0c3a287850e861e040b38d031a1214741368b1f0ce65b9c685401f81c6363c6bf844d1a69004e001807b000e059407187850e861d2414893e4800f040cbb480030e8a1cbc396874309ba134c6c580f1000613746c584d91b0636240718d7302460c2469f8a2304da19ccbbe87450e861d1cbe940038026000c07180330d2a001c018801f19b2359c6a98a8108a1007e018800700661a54009800301c61d143c287810e92011c114957303da00dc540801f1abe0e84bc8401f81c62a040d687190e921e0407187850e8a08a4ab981ed003e0b9454c93d90d2a01dc3da90872f2200d201bc749000e1e0407187850e8a011c114957303da0b9401881ad00661a54009800319ca335c38c979119d62074351888700a900c600380330d2a004c00180e30e8a1e143c08749008608a41728031006e339466b812f19d60144027848509621382028c7490e8a2a643a38cdf2f025e34bee8ce119c61434b7b90a3113a504466940378e921e0407187850e8a08a4ab9801f05ca2a649ec8a8104f2097c6af80359aca1a5401a8d592efe1ed443e86a90d46356a01ac7450e8e1d24266978d2fba356c6ae80a121ea050c44380351a0900c63a480070f02038c3c287450026010c1149573003e0b9454c93d900661a5400187471afa33646a98a81025e36040188d772f5a5e34bee8d7b014243d40a188871a1200d63df925880631a5407186a3011235e2003c00301c61d143a48035045207dc86982af23a2015c0038d7d19b233d401b8d76800f001c01a81f723a2015c3a2874904520abc8698013000600c412f8d5f19e2356401bc51511f900c60018749006a434c00381f723a2015c018874504520abc01980130e86339466b8ccb19be04bc02840078e9200d4869800303ee474402b805300621d1411482af0066004c3a181ad000e00dc6728ccb19be1c64028d1ab0a2a33ac59e804f8d46338201bc7430e8e1d2401b8cfb1a1e080c01cc009058900de34a8719006e36646ac86ab0d46364a01bc69504021ed43db887d0f861aa48d58cff0d4633da003c0e31afa336467a8d77000e080201ac0330d2a004c00180e30e8a1cbc39687850e8e1e0402180471afa336469e8d53006e07bc01c86b7006a360415782e9218a085c26087b50ce6421c6bb823d00a202e4257850d213d00e607180471a7a004c6a98cd9006e000c5408d7d0e86010c0d680330d2a1d1c35c8039055e469411f82170f6a1edc43e880d042a1e6419a86a3161e35e48eb86a912061d5c2be846f20d5011e0098043035a00cc34a800301c61e143c08047009e339466b87192f2633ac40e80390d46221c174805599c25bdc35497ea809f00cc0098043035a011c34a800301c61e143c08a81009e357c38c8d6500721a8c1748d5b234a1ed443e90f50d523574bc68d58809f00cc0098043035a011c01b869513125e4a023c6950026000c66a8d391a921aac38c8d450d46353a021c043008e335412f8d38808f09ac032404381c6336469e82591aa500e601986950e8a1d0c01c801301c61d240d680431a7a1e643fa40438d2a010c66a8d390d561a8c6a240438e8a1d0c3a38749012900e6009800301c633946af8d7d1a922a0412f8038806b00cc34a80130006038c70081ad01ca00d438c8ce51abe352454080398d6a5e4a01ac7430e8a1d240718747012a34f2019c0130006038c3a287430db65c7c6758d811b56359412f871b0359004e07187450f0a1d0c3a387810e92004c36d971f253e00cc6a782e1012900ce07187450f0a1e043a481f50289004e00986b30066) (ReplayFast.packedGroup 6 0xbc6388aad163e004402b8dc90c2639d4b778dcb197e4814089824c80af278c5d88c8900ab00ec152405197d20b6458f404996ca31c466089e3176212f460b90bb109a20d41e18b1e805b2ab40168c55080200f638180948027502c4c384bd04ba004c0178be9034e31c466080c5197e2f3458f402b93c62ec466084bd17d22d9401583f501421c8c38880890c76095a016c03d005a2d9201ec9e317621c14039849b144e069c1988be907960f3c58f402da81633041518be913c62ec4382802b834e0cfc58f40278012324a011c7010c2a014200bc11112f10016109835a8007000c9af84d7075e4d7c001801709ae0b3c002401780064d7c26b96ee800b278c001935f09ae55a426d800527ee0352002c003099a4d7a001d35f000a1344ab489e3209a005cc35802d00420e5c167800300564214a664017a6be13441d74005a696413400b935f0db2000c011898709c215cc7f383a5140600bc4f18005035a12ec1c983990f3a2b7c1428afa800b13842b196d114060ca49af86b91fce0e944f18de91cb20014013951f11fe411401e820b1c3e52341c7403daa3e23fc46c8b71041e49c44e940279fce0e9450189e3004e031c5d98baf06be2e52013c9e31fc6280c194935f0d721db40138be717aa2fac5e8865501620c4c40b92d511ae3cb428987290f5a106c2f3402793c63f8c501935f0d72526c4268823004e05446298fad1971009ea4d88470f5a213441a88dd066a4d7c35c8fe7074a280c3b693571d4e4b5420d8c7318b21c9421c821f25ba43a42f34005800a2cdc5b38b3f06c22d8a002c79d165e2d2c5a481551675000e9af84d526be137486d86510f16185c309864f0c6a000c4c3802b2d82009c01480172c8e3f9c3ac8167000a1e5403f4027802e591c7f38a0326be01b401186b9074a278c36c81650079000e501801712ee193c31a86390c3e1944309861721b6591c7f3935f059e01b401186b9074a261c017875913c65cec8428167000600b4002882902ba2904013904d00aa00f452a84eb0172179c19988c11096236c1a98a4314ca3a9c53140058ca2184c011935f1406005c4f18e45172238f47238e990db2413422495df26960012001c9e31fce194430981670c9e18d4501935f059e4214b9d8617002e436cb23806d00461ae41d289870eb25b0436c904d007a39145c88e3d1c8e3a64224934b000600160a08e49009200142cc80910f3a09ba024c0db00be08dc3ce81ac807b0ca4520802700aa00f47998f4300923b4202ac3291e5a3cfc76780498b6e089201eca4114aa128c5468a4914fe087c53040279e82397c7a28f470a8a00f2011c01713c6255c1144017804e015c00b809b00a9005e4ab80a50c6a18ec0138fe726be278c9ec908500ae2a64268861f074a261c3ac904d29d6135c2b9944b0e1a01240898053015a037c2bd8ff11102005c01180b70f3a2a3c5578a6701922aca05bcfe7074a280c4f18a87150a29fc0648a5e8047280c4c3802f016e261c01789e3004e3f9c9af86b9074a280c10480c101ae008c3ce8c011832032460e4023977a2fdc0118bf881af2df45c99381170103060bd8f9b0bd22e4c46088db11ce4aec5d78bad1eea2dd2024c9e3004e029431a863b27b24214024816a814b015c2aa8049004e3f9c3ac879727d2192c8e287870f16110c4ab91df0af2462c0b5405780ae278c01389571532193c31a83e480af0124270802700ae4d7c34389e31532029205bc0ff0359029686d86510c2612ba024c02726be261c3ac89e300921374328864f0c2618d405b89570459009e01380a501e603bc05f89e326be4ee4ab490db0ca218d4309904d018261ac06a40c18c2618d44f1802b24d203a2052c02705fe280c1974027804e0b7c06c80a50c9618ec4a340a5804e03641b6857901ea009e01387870f160b8430b861501360b3c0528acf05910296013809b059e1e1c30a86130f160b8430b8a57209a261c3ac80c10c9e18d406b80a501c6507484280290212042c87b86f1008d038e01386150c2e184c52b904d0136035c0b540a5814a05aa06bc64f0c6a0b3c9af8a5713c649a48c780d4814b193c31a82cf26be278c1c883e901a9026e30b861514ae1d6407688bb0c8e1e5c896816a804f4d7c052904d004e1374ab44027a54a192c31c863b01c603040528987128e270407880cb01ce026c2038855033a187c9af80f709a24d2ca638103004e044c0de906302d5009eb688fe71406035c0138163046603e2081cfbd2ac903e618580f881af00bc0d680d70b0203fe3ce8af115f64e0457e40f9ada24d7c35c8a03005e1db40e780f9035a1e740938af115fa26bc62840f99bd2396416d882d00ce177445988b710fa201cb4f81e727be0c646fe40f7aad20292078c0a51d6e4d7a052d2a50c9618ec31c80e301824fdcb95863b14ae029400e80e9a10a05aa072c3f92225038ebb580d081bf0ab414740d98f0e271a06bc79d00cd035636c84e1223e4214bec816a80cf2bd44f18b8b01ae019c82680d481af255c03340c98c26261c325802f0c3e4ae49c088f50af61ca442594372775019e6218a090011016630d832d0942016403386f70cba489c82b96c30191035661e82110022089c06a8c431c1a0cd45e381e5122a236405840d5811a089c61e80d7024e036408993bb0af6035206ccc3d0636)))) (q (q (ReplayFast.packedGroup 6 0x1af40ca4179802205e20c7c9fd0b89022612e8088831700441bf4189802209f2019c01104fd00860108032830f030c1584183802253020a2c0112bed050e157814281cb076c62b409580225a42044c705011101461fc8051012a004c07781830016261c01780e5026e023c95c89af11f2032446293590c2626540a24095812a04dc072c2e704ba060204ac6ff030e00ec17381830d2a0fe44c3809501ca31740c041878dfe06161fc906683070b9c06281818f3a035a07fc17b01fd04fe3aa813e814b0cdc19a80a4826304c49ac89e3130e55fc8c492a502ee00bc30a857f02c6121c0b4879d023e25441e0800b0e0a0102098c13111be22b49ac89e3130e55fc8c492a502ee00bc30a857f02c6121c2cf81690f3a047a098d359130e4a94017861502c604c40bb89af1c5205fe005817d8e0a04da0bbc1270f3a009a098d1892afe4d6433786b90ce605c40208169026105c695286150c6a5b8caab94850b1a53fa0b4c987005e15fc4f182e70fe604e406d93f91c4a0c8421d809682c7039c3ce80e88013002477a40138012004a070c00901c1018e00480628107002404141618012081a0aec0090571056600481be82ab00240db415180120b4a0a4c009068d051e004817681f7002407d4145801206920a1c009031d0506004834e827700245a3413980120a3209bc009034d04d600487f482670024241413180125de2097c0092aed04b600493f2825700243d2412980125b52092c0090269048e004929c823f0024bfa41118012559a085c009133504260048a3a820b00242ee4103801232a207fc009181d03f60048ba681f300245ff40f78012318207ac00918c903ce0048bd681e300245a940ef80122e6a075c00918d103a60048c2a81cf002463d40e38012294206fc0091521036e0048ab681b3002452e40d780122e5a06ac0091709033e0048b78819300245d040c780122f4a060c00917b502e60048b56816f00245b640b580122d3a058c009180502b60048b44814f002461040a580122f0a050c0091811026e0048b40812f00245f9409180122a2a03fc00914f901de0048aee80df0024582406980122d7202fc0091629016e0048b3880b300245634057801229a202ac00915b9014e0048b0080970024573404980122a8a015c009161d00360048a9a80170024015898724f2317c00589e30096377c309817d007600340248c1e809700244c3927918be002c4f1817d009600ec0068c1f07ea10ac04483e0809700245938b6b24f2317c0158cc9130e002c55a89e317265bbc83480a70c7631e49a2808b05b22fc2024c0e504ba3172015c0090026278c593817d074e002493c8c5f13c62e4c005802b183e12f45f88361034e0974044402b8012261c017800b156a278c5c983cd216e00340bd884d108e4d6485488dd0f5a0c0c20580b10c3e073200dc43b2616261c1a28765264203940bf8fbb00de3aba006c009130e00bc4f18b9300162ad402a8c908017002400d927918be06ec0068987001600ac01d8049153a29bc0c18310809300244c3927918be1004664800d16d6278c5c9800b017e268404280eb08c210c45f882d9164d00ae00590fa80370024005800d130e33243ce8c5f010200ac381400d80121af4ac1400b8012560c0048617130e00bc4f18b930d7a12f4a6c957b266a537c0808b6b17e205d4653828b074a0cd430f8b272982211c3d69028801300243b6801b13c60124006800b00960062024c00d00120d5c00540318602093c1289740801b0034018832d001100c64f1853d13c6002c37b865d01fa415c00493f70942184c91396c30061002e005800d80360124a82400b80b60024006849f04124d64005805b03ca2454822801b016a1db44d980cf0441003602d800900a60d1421d968d031204ac0068f9080a743ec004404ba7ee0162024c0490096027c02b404b80924fdc004804b00ee0e540f2891511b201a452382090cfa121403f805f143e014c88d407f80ee0e540f2891511b24fdc0348a47041219dc393904513c60d4c1b4406980ee079448a88d9072a002402593f70092101c30d813d0122025c33e848500d20da471f811300fe0b740e0409784120f4c04b804b001201249fb813d2869025e03b81e5122a23641ca80092ab24bd2048c049233e002203fc04b0e7e00241c2804927ee04f403b81e5122a23641ca867d06d2121471f8113223501de004804b27ee0124561813d0365012e024805713c600249fb807f148e04cc048807700124fdc03f8a470096079448a88d9072a5ccc24292f5172608443cd8afc812300249fb807f148e186c057804880ff082403bc39503ca245446c867d090a48bc004404ba7ee0024025839503ca245446c82090cfa1214917405fa44e0a6a02bcac3019606ca028c70100ed012600d80491f220022024c9e30366079448a8395013e19bc0ff4017802e090a016c3a520f60baa009c013281500ae30e8401012e00dc2b786390c764bb409b80d080274fdc009802b005a2ab4028809f08624bbc1df804908c6499c71c898725190146638801316ca00b4556808b1982278c0288bb0805b004c0158b651982278c5d88987080227f45f48b1f05b2185c0ca8085260500ae0098b651982111c4f18bb1005612f46388be9163e0b64045802c8027004c1ff89e31762305c4c380230d7a) (q (ReplayFast.packedGroup 6 0x3d2200ec1750039010e02280230dfe0ffc0278042808b193c01186ff07fe419c01d81ae8087419c01d8797061610d4500403f8076278c01c808d0d7a037c07a815501da0a9405840238086008c01f4043826e004c32a80172e3e00fc021804501ce278c0cc8038808b004cb8f803f008604dc02282710022005c77e8038808b004cb8f803f008604dc32a8017008a278c01c4045836206640134043826e195400b806f011a010cb93802a8087278c01c808d1cea4d64005805f2fe25ee430f92ef009500fe4f18017002604dc32a971f026a48e44708851007e004402686db00c6235c4698229008a296c030805b019e0c545bf85f302ce010a030c6551e16013201fc1350026016402a803f06b20cd40cf404d816e00fc17340458db65c7c09a842e80875904a70814b212100e635e818a8053187c00b808d0c6a4cd427a8029108e1eb401c85eb01fe012201fc213258a001201cc017011a4cd4b969407005100be06c80ad267e01a2014c0a506a90076a79818c802f044c00e802f02d601ec01c801707ea00a200bc039022600bc0b5807b003a005c328878b005318e414f401781a6280c00b80a1007201144f18029028e003406493f701ea00ac3238139022e05046ef80608073044c017816b00f600e2017c02f036900e60d9864e805f034c02680ed009a010c3238045003a00a4017803902ca044c4f18a0301a6005c0068081007e02a40e28e46809b011406989e31406005c06493f701ea00ac006804d0172045c09c404d81a6280c00b80a10052013402186470c3e06843c5804513c6051c00683af00ca31fc08886531f7d019601d83af0c720924023839108c10186015801302560d840ca817e808700a400b80d31406278c06493f701ea00ac022800d0ca2192c09c8065022e02840a08ddf0086004c0958195001500be083924d2e765c04017864a807300749fb80d31406005c0158011008a0034089816d02e6295c74981072e76108cb194029a7ee034c501801700560044022800d02260efc25e816d02e646dc52b8e38803b033405f863b011d005e501804501a606dc4f180390282007425e8147002e015c105949b109a20d40148429029a01c41ed910c805301140db8a0301a6278c00e84bd002e015c0a093f701be00e40a3949b0052068442387ad0156288c327861f1ef2002c0228a0313c6007425e81b7002e015c0a4817c8053280c32881492dfa04da00bc04513c6007425e81b7023a018400b81e100ca00a4328863900f6034200bc045036e278c501801d023a018401f83f5022605ac03d807901ba19444bb863901a207748a38017026a391a068c0d101570fd421380aa81bb01ec0db801d07ea15c41eb829e80c3280c1fa80610c9e192c1eb840b144602aea7b816e8053278c50181b701a6011400e803f097a0fd401c811303c2019432880a902be493401491e91bfe3e1a054c1e1022616c42e481532e7639146da8b911b86041445c909480cb07841fa85710af2288c7dc846105f204841f7834d26ee493201fd3f7008a499c99a401d81a6011450189e3007200449fb81b7022603840dd83bf007e1eac9df80a924ce02ac96d816b0c9e5494230801d09c21724c33403f808a06dc4f18a0301a60504070811d27ee00e400881bb077e051c06e80d50286044c01f806502d503760388197011901c60ee864b0f160392032c1131c8a166471e96e7099e13640d08dc30c9e2e440bd861f1c5a38bc92e841502b500fe02280d313c6280c0db93f70072004407081bb077e051c08e80d5021603bc0a081430236044c0b291b71b6a39142cc8e3d011a00ec09c817b00ca0c547178e3701ba538422c807112ce38ec3dc8e41082a105c276803e83770114089816d0fd246dc74940e1aa7a011450181b701a6278c0a080390022015c06d814901c205fa0dbc0d3007606bc0dac64f22de06ce0d385711fc106be1ff86390492418208bc08b023a0f0c16c8833028e212c25e8145014103b601d825d266a10ac06283231d5d00e601c80e2808b48dc08980448103032405c820b0055011630b8401037a58f4ab480ed08c20204297804502d627f4abf924c81db58f4ab480ed0c2e4c9420081bd03ba1af42168fb90ae6591c90d801d033600bcbf340d38226446c12596ee80c3193c2b98060811f3f840d340618c9e01840f580d70316015c04193bf011a069c21a842b01aa065c74f4061831607ac06b92ef019e0b9c046805b00ae042c83481a7019210ac21984350afe03540bd833924ba5bb40e5886110c620d43ff88c523d6152c0d780ef01063f14278808f03562e4c14188450236045c78082bf03da034c1878060835f18543d3408fa3d613ac2bf8fc517261c148b281370026023c3aa8a06834f1e5c834803a83170b9c0c0808d034e03bc02880d500ae05ec0d78613019200ec0d98b930e0a04dc3859667019e014406a803b07fe0924230840b2dda217c42b818b00a906ce1ff805101aa13d4a7988c3118e23bc43292e1026e1c3c1248461081610c4b7680ce835f014406a817b01de010c6ef8b930026195c0d7935925ee03f20d7c0ef019215fc4de41a785ce008c0c041a58bc2141a0cbc5e1032d066e2f0819a805f18b4017418d831a00ba0d1c611005d0686305802e8037126c00d419f813e0eea0ccc0111e11065600886628327) (ReplayFast.packedGroup 6 0x16040d3861f009e04dc0119381001600f437b865d24ce020c833803b000d00263ce804b002a011c4f18027016a01640348009011a12f41fa94df266a10ac00b858101b20224933809b034e04dc01183e32582187c3619381046e2134423800b10461eb437b865d02c20624019902920ce0824036817501763e1a013c79d0096005402389e300820824105813500a6017c04684bd07ea10ac00b8027034e4b0430f88470f5a5cb4814800b02ea0a4c1f6807d069a378a025c30d266a0492020c79d002a011c020805300be02342158017034e0d6c30f884d108e20d43d682c32e5a04cc01e800a8083010409b804b266a013e3888089276655a2025c08d002a278c19480190e0a002c02784f5001f3cc47c1800f07950106046833f0f3a00544f18041109a060c1ad8729002e006406394550c3e4e0400580350cf1010646e883511de3a9c1e192b90026002c04c8149031e024201bc001016202b44f180d500ee082c053831502b20c84046801706b6213441a83c3058601fc04286170326006eb868b0b0335000604780010642278c047800101aa02c400583ff0d7a056402187610e1e092423084311fc200a48b740018036000404480428037000400580370082006c9ac89e300a20fe40b1804d011a419c2c086ff0026195c025879d2f72031a025c09701ee1d5ca494041806e4d644f1805107f2000400581130082058c046906709ea1bfc0098657009a1604049879d0096025a049c08d0b020fe483386ff0026195c08989e300a20004063804b866a1d5c9ff82830c264eec9a3873f20050106000801a806f0234000800b006e1bfc009816309ea195c4f186e102ee23d447c857f090e26bc45488952a52167c38a8138806f000400d89e300a20fe4005803701260104025884f11f213d44f180510dc21c9c00a83548097278c028800100360fe401b80410016024c0bb857f09ea00ec45688c5232e47ac027861f03a21e5c18590392c7612148cd804b13c64b3c17583cb0e26157c7cb404193c604e4020813a8127039c02080f2811f0abc4f186fb011e01441fc80c5012601e401b40938df60612047c32101031c14021404b8b3e004a023c0472af603dc9ac924b0262004c952943900f5011e509957b26b21e7406392a50083185402040278136082c025401d811a14340898617004e002c00e84f5184a1ecc4dd94c7037a02142bd848502ea146c8ff85ec804f14340898617007a011c0138c250f6626eca6381bd027a17ec88b864e808f185c2bf80470196023c202808102ea48dcab4850d022606e400b80b3222e0812040c57f0101023e0898617037a05d4040c9950bd1011e01e80a70c2e230442580af13c602dc17381450359007608980e7004e185c00584f5008e0fec00e81c111860214449851900eb158cab4404781ce002c27a80270226029c03a884713c600ec04081750622043c08694f3008e230c329902281030b9c19b86df016e060c0d6407581ce13d430b87ad11c6465ca79861f02ea1b7c0dc81bd016e1e2495a828725e2004c95991172e72229200ec03d07f6002c00e81bc80e71c3c7514067811a160409b82af002e008c1a4814902f6022c0c887f9035500f604c803c8083278c03a81a106e6278c01d86170f0e0cd40208013006a020400580e9023e049c27a857f00ce04dc32d870f017606945fd83cb1d7d019e32c93f125c101060b181a102ee15fc33789e30c2e121c3ce8073023e002cb1d952b0cae22b435c8041121605c403340818f3a01ee4f186170f16039c06d80270fe60b9c09c81a1209215fc190807b012e38942428081090e004a040c787006a002c96781370cb204fa03dc01b012501e601d807313c600d400986170f3a036c01387f3016e04a40d082a5064205a41e8407393c600d4009861701d2184c08f81270362014a01ac61300e601e403d878713c6197430b803b0176024408f80e901f200d44aa9425016900d64f180350e0a0cf40638137013a014a03dc07900e6278c3c3807b06421e7401a8705012e0cf409b809d035901ee03c878713c6197430b8613007602ec4aa879d01ce036c0969425016d01e64f1807480e7278c039807583d6035a039c9e317f60684309861700e601d43ce809080eb0684309815702ed01ce06d8157004d01c607880e700de03bc0bc80b080c32744030403d93c655f400083fb007a019600c80638e0a008a030c6172e1a486c978404d82a2019a004c001016e0024022c79d01690026ab4842b0c2e04041fd814b08c1000603a800907f652dc0c681750eca0d1457480450026000432b806128a90026004843d29c9002635e807500120a0c02280130002195c4f180510dc623d447c88c5009a05d40c6806302620194728879d0b02040a032c0f32a9603aa031c0c701d25ee4031404d808a004c000800913c601441fd83ed0e721e5c30f804d034600dc1689742809b195c14186e311f22314026813102c61e74bf88102809b031c07497b91ef20132031d4f30099018630f956302c500261fd83eb0e720fbc0c68175008a004c000865713c6014402e87010f2e187cab180f301d20024617806e8003011415783fb033a002c37d870509360a74039971f029e1b6c00a90ff018a0c5c0f480011eee3a1c17981f30f92381c03d8f00809f156c0d2404d824e40f4033404587f6))) (q (q (ReplayFast.packedGroup 5 0x8c03780e30ec21c3c126824927c1006e00480070002002c00d801313c61e7406b800f00a5006e0b18855011a278c000800b003604dc3b08bfb03161e7404882a52d1e049a00dc001011a13d497088fb10ca19644f1879d0316024459892f708164624026400f8d920652004c007001201140058001001e05e4013400f93c60602004c00713c60024008805513c60234008800b00020f3419b807100b20a64143840b1f964a8cb0f4009800e00044f1800b011a005c0048287001e03bc00d805713521ff44778fca8037002c0078001050e02341e689e30c2e064c02a8315003e23ec41c82bf010a006a00fc08d0016278c00780ef000200661438fca801f00041438017011a0f344f190bb109a23bc7e580708013005c046800113c6016c07890bb09ea2134423824d11de1eb406c86e10802185c39285e70bda187c0ba8060800f278c0048065000e278c0074009800e00444f1800900b2003e0408bfa8013001c4f18001013e0e943828137002201545fd8155003e3f7c033815c800f1c1400380cb13c6062c0038009001e048c0008337026e023400c8765054a009c04a80131cce030c0bb808d00020f34010838d12ce489200cc00102460cdc09b8019004a009e3ce8052804b04dc04a832d00250066046817b00760a9409380c110ba00aa007c6fb055e028c833807880130204003c009000e00041e6808d002e42ec4268847109e20d43d787ad0ffe1c1409b80230692003c97785f30c3e009401789a901c6012418a820b0d86547c7d885110585003e1a4885b011a0004007840b231200940a4801903221604034402581be08ac0754019802e02344d48148801f02340008b310291001e0318017011a278c000834900ae020c003817b26b206ac07e87f90b021eb415485e88013278c0c0800900020cdc1e6800f0f3a02d400a86b9024a014c0c1884d0f5e01d438e40158dee197404693cd224a5d4c3858276801f278c00c400980020f344f18409003200d403540078076278c32e86f712aa001a000c001006e00240b1800900de278c07780f101ce12f499a80f3067e013c09b4009809600544f18009016e0b9c0d6820b004e0ca400c800f01b6022c01288331096526c1ad8097022604b421d94552776184c88d8a11096612b4a5190d11cb5003e013808d13c60064194800905ce02dc0d6820b0096005401e800b09ea00c438781a5001d00c601e89b3026e06b44f182e70796025c01883ce804f278c00482e7016e06b4105804b097a4cd404b949b109a20d41618025010a036c702805d007a00ec976804f18b9002602389e30f3a002406b80fd07ea4cd42158017011a) (ReplayFast.packedGroup 4 0x4d2400b81ab00161c143fc81910045001600380e7003a001c081800f016e02340738001000a00441a492370016187c143823a8023001c081800f016e023400089e305ce039c3f990bb109a23bc00880190015004600280070206003c00083cd002a1b544f1800705ce00043f990bb079a003c00a884d104602dc14b820b026e1ae407b8617052e04947d68679012d00160038103001e02dc04685810002278c173833701ce004c016812f000a02f4428800b1c2e05f2007c007011a00044f182e701ce00243f9800d01962154005801309ea003c85d947d1099003e0038009001a0074073400d800e278c3f980f7011a1604073800105ce0cdc1e6810901b605ec8248119022604e408a93bb0c264d1cae0864b0c3e503481490371182231c2278411081e212c4008865035242dc8fc808703e24af47764009800e039c04689e305ce000400b86bd008603ec06d8705049a002a003c9e3000e002c004801b07fe00e400786ff011a1af4833804300761c3c32d81a5017600fc01d80430d7a005c0468001001a007c218818718590036006802b0022093200fc08d09ea1af400b8001079a007c0bd82a51d360a640ed8196803f010c38786bd01c60924008802922de01ca007c00113c6002400d8039000e002c009800f07fe000404680170d7a)) (q (ReplayFast.packedGroup 1 0x102c31a80e7011a278c1738001002e002491b80b701b62cc490189a8800b001c073808d0002278c17383370206160400780b7000a036c006808b02f6) (ReplayFast.packedGroup 0 0x64fdc003800526b2000407b807b2549000600380052312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42579 : (runProg 6 (evenMask 217) (s42579,get4 s42579 0) p42579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h100 h112 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u108 := (R u112 (R u100 (R u76 Z2286 76) 100) 112)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4598,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1542 126),(R Z5539 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),Z6837,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z996,Z4982,Z996,Z996⟩,⟨(R u65 Z1704 65),Z5762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,Z6993,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z418 65),Z3829,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5125 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1914,Z6102,Z1914,Z1914⟩,⟨(R u126 Z2818 126),Z7332,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z625,Z4255,Z625,Z625⟩,⟨Z1365,Z5335,Z1365,Z1365⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z7690,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z4683 u120 120),Z908,Z908⟩,⟨(R Z1578 u63 63),(R Z5584 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2412,Z6894,Z2412,Z2412⟩⟩,⟨⟨Z293,Z3694,Z293,Z293⟩,⟨Z1064,(R Z5026 u120 120),Z1064,Z1064⟩,⟨(R u100 Z1752 100),(R Z5808 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u119 Z2644 119),(R Z7068 u80 80),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R Z464 u12 12),Z3868,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1207,(R (R Z5184 u84 84) u120 120),Z1207,Z1207⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z7497 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,Z4318,Z654,Z654⟩,⟨Z1392,Z5380,Z1392,Z1392⟩,⟨(R (R Z2162 u46 46) u58 58),Z6646,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,(R Z7759 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,(R Z4904 u84 84),Z942,Z942⟩,⟨(R u127 Z1597 127),(R Z5622 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2443 127),Z6926,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3737,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5064 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z1794 100),(R Z5860 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,Z7135,Z2671,Z2671⟩⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7542 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z704 u80 80),Z4414,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1427,(R Z5428 u120 120),Z1427,Z1427⟩,⟨Z2226,Z6732,Z2226,Z2226⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4941,Z977,Z977⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5650 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z6957,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3783,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1124,(R Z5093 u84 84),Z1124,Z1124⟩,⟨(R (R u100 Z1866 100) u108 108),Z6002,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7293 u80 80),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4167 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,Z5290,Z1322,Z1322⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6434 u108 108),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7592,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4535,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1481,Z5479,Z1481,Z1481⟩,⟨Z2295,Z6793,Z2295,Z2295⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z4614,Z864,Z864⟩,⟨Z1547,Z5549,Z1547,Z1547⟩,⟨(R Z2347 u125 125),Z6854,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z265,Z3661,Z265,Z265⟩,⟨Z1038,(R Z4988 u120 120),Z1038,Z1038⟩,⟨(R Z1734 u36 36),Z5777,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2605,Z7003,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5151 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z1922 u69 69),Z6126,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u119 Z2864 119),(R Z7398 u80 80),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z631,Z4274,Z631,Z631⟩,⟨Z1373,Z5342,Z1373,Z1373⟩,⟨(R u121 Z2119 121),(R Z6554 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z7695,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z912 u84 84),(R Z4698 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1582,(R Z5605 u120 120),Z1582,Z1582⟩,⟨(R (R Z2426 u48 48) u63 63),Z6898,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R Z297 u69 69),Z3710,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1073 u69 69),Z5042,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1756,(R Z5814 u120 120),Z1756,Z1756⟩,⟨(R u119 Z2651 119),(R Z7074 u80 80),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z472,Z3955,Z472,Z472⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5190 u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1960,(R Z6294 u80 80),Z1960,Z1960⟩,⟨(R u57 Z2947 57),Z7510,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4334,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1396,(R Z5394 u120 120),Z1396,Z1396⟩,⟨(R Z2185 u108 108),(R Z6674 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,(R Z7838 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R Z4910 u84 84),Z961,Z961⟩,⟨Z1611,Z5628,Z1611,Z1611⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6933 u80 80),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3750,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1106,(R Z5073 u84 84),Z1106,Z1106⟩,⟨Z1817,(R Z5869 u120 120),Z1817,Z1817⟩,⟨Z2679,(R Z7193 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R Z515 u12 12),(R Z4126 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1990 7),Z6382,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7562 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4431,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1439 76),Z5435,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2233,Z6737,Z2233,Z2233⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3609,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4950,Z981,Z981⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6965,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3789,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,(R Z5102 u84 84),Z1128,Z1128⟩,⟨(R (R u100 Z1870 100) u108 108),Z6018,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7299 u80 80),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4182 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨(R (R Z2055 u36 36) u48 48),Z6454,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z3059 121),Z7603,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z782 u48 48),Z4546,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1490,Z5497,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6802 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,Z4635,Z879,Z879⟩,⟨Z1556,(R Z5563 u120 120),Z1556,Z1556⟩,⟨(R u126 Z2384 126),(R Z6886 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z270,Z3674,Z270,Z270⟩,⟨Z1047,Z5010,Z1047,Z1047⟩,⟨(R u100 Z1740 100),Z5784,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2611,Z7055,Z2611,Z2611⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨Z1191,(R Z5159 u84 84),Z1191,Z1191⟩,⟨Z1928,(R Z6154 u108 108),Z1928,Z1928⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7413 u80 80),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z644,Z4291,Z644,Z644⟩,⟨Z1379,Z5347,Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z6594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7742,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R Z916 u84 84),Z4703,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u127 Z1586 127),Z5611,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u112 Z2431 112),Z6918,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z308 7),Z3719,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5049,Z1077,Z1077⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨(R u119 Z2657 119),Z7082,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u76 Z478 76),Z4059,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5197,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1968,(R Z6322 u80 80),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7516,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z684,Z4363,Z684,Z684⟩,⟨Z1403,Z5406,Z1403,Z1403⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z4919 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1623,Z5639,Z1623,Z1623⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R Z6939 u80 80),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3756,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1112,(R Z5079 u84 84),Z1112,Z1112⟩,⟨(R u100 Z1850 100),Z5966,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2690 u36 36),Z7210,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4138 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,(R Z5265 u120 120),Z1288,Z1288⟩,⟨(R u71 Z2010 71),Z6402,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7578,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4451,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,(R Z5440 u120 120),Z1461,Z1461⟩,⟨(R Z2238 u108 108),Z6753,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3620,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z985,Z4957,Z985,Z985⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,Z6971,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z367 71),Z3801,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5116 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1876,Z6050,Z1876,Z1876⟩,⟨(R u119 Z2758 119),(R (R Z7303 u80 80) u108 108),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z4211,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1340,Z5314,Z1340,Z1340⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6486,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u64 Z3089 64),Z7637,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4566,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1498 u125 125),Z5504,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,Z6809,Z2323,Z2323⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,Z4643,Z895,Z895⟩,⟨Z1574,(R Z5578 u120 120),Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z6890,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3689,Z289,Z289⟩,⟨Z1054,(R Z5018 u120 120),Z1054,Z1054⟩,⟨Z1746,Z5794,Z1746,Z1746⟩,⟨(R Z2635 u55 55),Z7061,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,⟨Z1199,(R Z5170 u84 84),Z1199,Z1199⟩,⟨(R (R Z1948 u46 46) u54 54),Z6182,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z7442 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R Z650 u69 69),(R Z4303 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1388,(R Z5370 u120 120),Z1388,Z1388⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7752,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z4715,Z935,Z935⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6922,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3729,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R Z5058 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1789 u36 36),(R Z5854 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2666,Z7097,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z482 76),Z4091,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R Z7527 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z699 u80 80),Z4391,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1412,Z5413,Z1412,Z1412⟩,⟨Z2200,Z6718,Z2200,Z2200⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3579,Z87,Z87⟩,⟨Z973,Z4931,Z973,Z973⟩,⟨Z1637,(R Z5644 u120 120),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6946,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3776,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R Z5084 u84 84),Z1118,Z1118⟩,⟨(R u100 Z1857 100),Z5986,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2706 100),Z7225,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4150 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5279,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7588,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4459 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5470 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6779 u80 80),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3637,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z989,Z4973,Z989,Z989⟩,⟨(R u65 Z1698 65),Z5748,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u58 58),Z6982,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5121 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1894,Z6078,Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z7324,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z605,Z4235,Z605,Z605⟩,⟨Z1352,Z5325,Z1352,Z1352⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6506,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7654,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4578 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1535 126),Z5516,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z6829,Z2332,Z2332⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4602,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 Z1544 126),Z5540,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),Z6839,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1706,(R Z5765 u120 120),Z1706,Z1706⟩,⟨Z2596,Z6995,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R Z5145 u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1919 u69 69),Z6114,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2821 u120 120),Z7337,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z626,Z4262,Z626,Z626⟩,⟨Z1369,(R Z5337 u120 120),Z1369,Z1369⟩,⟨(R u121 Z2112 121),Z6538,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z7691,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z4686,Z909,Z909⟩,⟨(R Z1579 u63 63),Z5598,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6895,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z3696,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1067,Z5027,Z1067,Z1067⟩,⟨(R u100 Z1753 100),Z5809,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u119 Z2645 119),(R Z7069 u80 80),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u76 Z467 76),Z3875,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1210,(R Z5185 u84 84),Z1210,Z1210⟩,⟨Z1955,(R Z6218 u108 108),Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z7499,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,Z4319,Z657,Z657⟩,⟨Z1393,Z5384,Z1393,Z1393⟩,⟨Z2171,Z6654,Z2171,Z2171⟩,⟨Z3319,Z7761,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z4905 u84 84),Z943,Z943⟩,⟨(R u127 Z1598 127),Z5623,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2444 127),Z6927,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3738,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5067 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z1796 100),(R Z5863 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2673,Z7158,Z2673,Z2673⟩⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5232 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7547,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,Z4415,Z705,Z705⟩,⟨(R u76 Z1430 76),Z5429,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2228,(R Z6733 u80 80),Z2228,Z2228⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z4946,Z978,Z978⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5714 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2544 121),Z6960,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3784,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1125,(R Z5096 u84 84),Z1125,Z1125⟩,⟨(R u100 Z1867 100),Z6006,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7294 u80 80),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4170 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1325,(R Z5300 u120 120),Z1325,Z1325⟩,⟨Z2030,Z6438,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7593 u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4539,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1484,(R Z5485 u120 120),Z1484,Z1484⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z4615,Z875,Z875⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6879 u108 108),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨Z267,Z3663,Z267,Z267⟩,⟨Z1041,Z4989,Z1041,Z1041⟩,⟨(R Z1735 u36 36),(R Z5780 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2607,(R Z7023 u108 108),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z428 65),Z3839,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5152 u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z1923 u69 69),Z6138,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z7400 u80 80),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z632,Z4275,Z632,Z632⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨(R u121 Z2121 121),Z6562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3209 126),Z7703,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z4699 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u127 Z1583 127),Z5606,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2427 u63 63),Z6899,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z298 u69 69),Z3712,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1074 u69 69),(R Z5044 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1757,(R Z5825 u120 120),Z1757,Z1757⟩,⟨(R u119 Z2652 119),(R Z7075 u80 80),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,⟨(R (R Z1231 u84 84) u120 120),Z5193,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1962,(R Z6298 u80 80),Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7512,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4339,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨(R Z2186 u108 108),Z6682,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3328,(R Z7844 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4911 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1612,(R Z5629 u120 120),Z1612,Z1612⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R Z6936 u80 80),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3752,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1107,(R Z5074 u84 84),Z1107,Z1107⟩,⟨(R u100 Z1845 100),Z5954,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2681,Z7202,Z2681,Z2681⟩⟩,⟨⟨(R Z517 u12 12),(R Z4127 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),Z5242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),(R Z6386 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7568,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z714 7),Z4439,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1442 u84 84),Z5437,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2235,Z6746,Z2235,Z2235⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4952,Z982,Z982⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6966,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3792,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5106 u84 84),Z1129,Z1129⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u119 Z2748 119),(R Z7300 u80 80),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4183 u84 84),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1337,Z5308,Z1337,Z1337⟩,⟨(R (R Z2056 u36 36) u48 48),Z6458,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u121 Z3060 121),Z7616,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4547,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1495 u125 125),(R Z5500 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6804,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z4638 u120 120),Z882,Z882⟩,⟨Z1558,Z5564,Z1558,Z1558⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6887,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨Z271,Z3675,Z271,Z271⟩,⟨Z1049,Z5012,Z1049,Z1049⟩,⟨(R u100 Z1741 100),(R Z5786 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2612,Z7058,Z2612,Z2612⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨Z1193,(R (R Z5162 u84 84) u120 120),Z1193,Z1193⟩,⟨Z1931,Z6162,Z1931,Z1931⟩,⟨(R (R u119 Z2874 119) u120 120),(R Z7418 u80 80),(R (R u119 Z2874 119) u120 120),(R (R u119 Z2874 119) u120 120)⟩⟩,⟨⟨(R Z646 u69 69),Z4295,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1381,Z5348,Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3256 127),Z7743,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z4710 u120 120),Z917,Z917⟩,⟨(R u127 Z1588 127),Z5612,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u112 Z2432 112),Z6919,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 Z309 7),Z3725,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5051 u120 120),Z1079,Z1079⟩,⟨Z1779,(R Z5832 u120 120),Z1779,Z1779⟩,⟨(R u119 Z2658 119),Z7084,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u76 Z479 76),Z4063,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,Z5199,Z1235,Z1235⟩,⟨Z1969,(R Z6326 u80 80),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z7517,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z685,Z4370,Z685,Z685⟩,⟨Z1405,(R Z5409 u120 120),Z1405,Z1405⟩,⟨Z2194,Z6713,Z2194,Z2194⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z4921,Z969,Z969⟩,⟨(R u64 Z1625 64),(R Z5640 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2507,(R Z6940 u80 80),Z2507,Z2507⟩⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨Z1113,(R Z5080 u84 84),Z1113,Z1113⟩,⟨(R u100 Z1851 100),(R Z5970 u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2694,Z7213,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z523 76),(R Z4139 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5266,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2012 71),Z6406,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4455,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1464,Z5441,Z1464,Z1464⟩,⟨(R Z2239 u108 108),Z6762,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,(R Z4963 u120 120),Z986,Z986⟩,⟨(R u65 Z1692 65),(R Z5744 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6976,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z370 71),Z3803,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1877,Z6054,Z1877,Z1877⟩,⟨(R u119 Z2761 119),Z7318,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4214,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6494,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R u64 Z3090 64),(R Z7639 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1499 u125 125),(R Z5506 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,Z6811,Z2325,Z2325⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z4675,Z897,Z897⟩,⟨(R Z1575 u63 63),Z5579,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u126 Z2393 126),Z6891,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3690,Z290,Z290⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨(R u100 Z1749 100),Z5803,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2637,Z7062,Z2637,Z2637⟩⟩,⟨⟨Z458,Z3862,Z458,Z458⟩,⟨Z1200,(R Z5178 u84 84),Z1200,Z1200⟩,⟨(R (R Z1949 u46 46) u54 54),Z6186,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z7490,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4305,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1389,Z5371,Z1389,Z1389⟩,⟨(R (R Z2157 u46 46) u58 58),Z6634,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7754,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z4721 u120 120),Z938,Z938⟩,⟨(R u127 Z1592 127),Z5617,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6923,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3732,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5060 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1790 u36 36),Z5855,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z7105,Z2667,Z2667⟩⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,⟨(R u57 Z1250 57),Z5209,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7529,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z700 u80 80),Z4403,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1421,(R Z5415 u120 120),Z1421,Z1421⟩,⟨Z2206,Z6720,Z2206,Z2206⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z974,(R Z4934 u120 120),Z974,Z974⟩,⟨Z1643,Z5645,Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6948,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1119,(R (R Z5085 u84 84) u120 120),Z1119,Z1119⟩,⟨(R u100 Z1860 100),Z5990,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7232,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z531,(R Z4151 u84 84),Z531,Z531⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5282 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6422,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u121 Z3046 121),Z7589,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4462,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5471,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6780 u80 80),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3413⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3641,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z990,(R Z4976 u120 120),Z990,Z990⟩,⟨(R u65 Z1700 65),(R Z5750 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6986,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5122 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1897,Z6082,Z1897,Z1897⟩,⟨(R u126 Z2807 126),Z7325,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z609,Z4239,Z609,Z609⟩,⟨Z1358,Z5327,Z1358,Z1358⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u128 128),Z7676,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4579 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z1536 126),Z5517,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z6832,Z2334,Z2334⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4603,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1545 126),Z5545,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2345 u125 125),(R Z6844 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1025,Z4986,Z1025,Z1025⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2599,Z6996,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5146 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z1920 u69 69),Z6118,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7355,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z628,Z4263,Z628,Z628⟩,⟨Z1370,Z5338,Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6542,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7692,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z4687,Z910,Z910⟩,⟨Z1580,Z5599,Z1580,Z1580⟩,⟨(R Z2423 u48 48),Z6896,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3707,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1070 u69 69),(R Z5033 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z1754 100),(R Z5811 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u119 Z2646 119),(R Z7072 u80 80),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u76 Z469 76),Z3881,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1222,(R (R Z5187 u84 84) u120 120),Z1222,Z1222⟩,⟨Z1957,Z6226,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7506,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,Z4330,Z663,Z663⟩,⟨Z1394,(R Z5387 u120 120),Z1394,Z1394⟩,⟨Z2180,(R Z6658 u108 108),Z2180,Z2180⟩,⟨Z3322,(R Z7764 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z4906 u84 84),Z954,Z954⟩,⟨Z1600,Z5626,Z1600,Z1600⟩,⟨(R u127 Z2446 127),(R Z6928 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3739,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R (R Z5070 u84 84) u120 120),Z1103,Z1103⟩,⟨(R u100 Z1797 100),Z5864,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2675,(R Z7173 u80 80),Z2675,Z2675⟩⟩,⟨⟨Z493,(R Z4122 u84 84),Z493,Z493⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),Z6374,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7548 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4427,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1432 76),Z5433,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2230,Z6734,Z2230,Z2230⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z4947,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u128 128),Z5715,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z6961,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3786,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1126,(R (R Z5099 u84 84) u120 120),Z1126,Z1126⟩,⟨(R (R u100 Z1868 100) u108 108),Z6010,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7297 u80 80),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4171 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨(R (R Z2052 u36 36) u48 48),Z6442,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7594,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4542 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1485,Z5486,Z1485,Z1485⟩,⟨Z2313,Z6796,Z2313,Z2313⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z876,Z4627,Z876,Z876⟩,⟨Z1554,(R Z5556 u120 120),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6884,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z268,Z3670,Z268,Z268⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨(R Z1736 u36 36),Z5781,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2608,(R Z7032 u108 108),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z430 65),Z3840,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5154 u84 84) u120 120),Z1182,Z1182⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7409 u80 80),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z635,Z4278,Z635,Z635⟩,⟨Z1376,Z5344,Z1376,Z1376⟩,⟨(R u121 Z2123 121),Z6574,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7728 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z914 u84 84),Z4701,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1584,Z5608,Z1584,Z1584⟩,⟨(R u112 Z2428 112),Z6901,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 Z305 7),Z3713,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),Z5045,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1758,Z5826,Z1758,Z1758⟩,⟨Z2655,(R Z7077 u80 80),Z2655,Z2655⟩⟩,⟨⟨Z476,(R Z4051 u84 84),Z476,Z476⟩,⟨(R Z1232 u120 120),Z5194,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1963,(R Z6302 u80 80),Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z7514,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4358 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1399,Z5403,Z1399,Z1399⟩,⟨Z2187,(R Z6690 u108 108),Z2187,Z2187⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4915 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z6937 u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3753,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5075 u84 84),Z1108,Z1108⟩,⟨(R u100 Z1847 100),Z5958,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2684,Z7204,Z2684,Z2684⟩⟩,⟨⟨(R Z518 u12 12),(R Z4130 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5244 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1995 7),Z6390,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7572,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4446,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,Z5438,Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6750,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨Z983,Z4953,Z983,Z983⟩,⟨(R u1 Z1672 1),Z5738,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z6967 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z364 71),Z3795,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z5112 u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R u119 Z2749 119),(R Z7301 u80 80),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4191,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1338,(R Z5310 u120 120),Z1338,Z1338⟩,⟨(R u100 Z2057 100),(R Z6478 u108 108),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3071,Z7630,Z3071,Z3071⟩⟩,⟨⟨Z811,Z4555,Z811,Z811⟩,⟨(R Z1496 u125 125),Z5501,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6807,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R Z4639 u120 120),Z885,Z885⟩,⟨Z1564,(R Z5574 u120 120),Z1564,Z1564⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6888,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨Z287,Z3677,Z287,Z287⟩,⟨Z1051,Z5013,Z1051,Z1051⟩,⟨Z1743,Z5790,Z1743,Z1743⟩,⟨Z2613,Z7059,Z2613,Z2613⟩⟩,⟨⟨Z446,Z3859,Z446,Z446⟩,⟨Z1195,(R Z5163 u84 84),Z1195,Z1195⟩,⟨Z1937,(R Z6174 u80 80),Z1937,Z1937⟩,⟨(R u64 Z2895 64),(R Z7421 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z647 u69 69),Z4299,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1384,(R Z5349 u120 120),Z1384,Z1384⟩,⟨Z2131,Z6610,Z2131,Z2131⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7746,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R Z4711 u120 120),Z924,Z924⟩,⟨(R u127 Z1589 127),Z5613,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6920,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3726,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,Z5052,Z1082,Z1082⟩,⟨(R Z1787 u36 36),Z5833,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2659,Z7093,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z480 76),Z4067,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1239 57),Z5200,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1971,(R (R Z6334 u80 80) u108 108),Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R Z7518 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z686,Z4371,Z686,Z686⟩,⟨Z1407,Z5410,Z1407,Z1407⟩,⟨Z2196,Z6715,Z2196,Z2196⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z4926,Z971,Z971⟩,⟨(R u64 Z1626 64),Z5641,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2509 57),(R Z6941 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3763,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5082 u84 84),Z1114,Z1114⟩,⟨(R u100 Z1854 100),Z5974,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2695 100),Z7216,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4146 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5274 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6410,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z3033 57),(R Z7584 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4457 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5461 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),(R Z6764 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3633,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z987,Z4964,Z987,Z987⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6978 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z386 u80 80),Z3805,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1143 7),(R Z5118 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R Z2770 u125 125),Z7321,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z599,Z4223,Z599,Z599⟩,⟨Z1346,Z5321,Z1346,Z1346⟩,⟨(R u100 Z2069 100),Z6498,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3091,Z7641,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z840 65),Z4571,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1530 126),Z5511,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2326,(R Z6814 u108 108),Z2326,Z2326⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z4679,Z899,Z899⟩,⟨(R Z1576 u63 63),(R Z5581 u120 120),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2394 126),Z6892,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨Z1058,Z5021,Z1058,Z1058⟩,⟨(R u100 Z1750 100),(R Z5804 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u119 Z2640 119),Z7063,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1203,(R (R Z5180 u84 84) u120 120),Z1203,Z1203⟩,⟨(R (R Z1950 u46 46) u54 54),Z6190,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2901 u54 54) u55 55),Z7491,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨Z652,Z4306,Z652,Z652⟩,⟨Z1390,Z5373,Z1390,Z1390⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6638 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7755 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z4722 u120 120),Z940,Z940⟩,⟨(R u127 Z1594 127),Z5619,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),Z6924,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3733,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1099 u54 54),(R Z5062 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1791,(R Z5857 u120 120),Z1791,Z1791⟩,⟨Z2668,Z7126,Z2668,Z2668⟩⟩,⟨⟨Z484,(R Z4110 u120 120),Z484,Z484⟩,⟨(R u121 Z1265 121),Z5216,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7537,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4410 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u76 Z1423 76),Z5418,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z4935,Z975,Z975⟩,⟨(R Z1654 u128 128),(R Z5647 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),Z6953,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3780,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R Z5086 u84 84),Z1121,Z1121⟩,⟨(R u100 Z1863 100),Z5994,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2719,Z7246,Z2719,Z2719⟩⟩,⟨⟨Z535,(R Z4154 u84 84),Z535,Z535⟩,⟨Z1316,Z5283,Z1316,Z1316⟩,⟨(R u71 Z2021 71),Z6426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),Z7590,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4463,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1473 u61 61),Z5476,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z6782 u80 80),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z992,Z4977,Z992,Z992⟩,⟨(R u65 Z1701 65),(R Z5758 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6988 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5123 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1903,(R Z6086 u108 108),Z1903,Z1903⟩,⟨(R u126 Z2815 126),(R Z7328 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z620,(R Z4243 u120 120),Z620,Z620⟩,⟨Z1359,Z5329,Z1359,Z1359⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u108 108),(R Z7683 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1539 126),(R Z5518 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6833,Z2336,Z2336⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4610 u120 120),Z859,Z859⟩,⟨(R u126 Z1546 126),(R Z5548 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),Z6846,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z262,Z3651,Z262,Z262⟩,⟨Z1032,Z4987,Z1032,Z1032⟩,⟨Z1729,(R Z5776 u120 120),Z1729,Z1729⟩,⟨Z2602,Z6999,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5148 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1921 u69 69),Z6122,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u119 Z2863 119),Z7360,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z629,Z4271,Z629,Z629⟩,⟨Z1372,Z5341,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6546,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7693 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z4695,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1581,Z5602,Z1581,Z1581⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6897 u108 108),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R Z296 u69 69),Z3708,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1072 u69 69),Z5034,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨Z2647,(R Z7073 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u76 Z470 76),(R Z3903 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1229 u84 84),(R Z5188 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1959,Z6286,Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z7508 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4331,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1395,Z5388,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3324,Z7766,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z4908 u84 84),Z958,Z958⟩,⟨Z1606,Z5627,Z1606,Z1606⟩,⟨(R u112 Z2482 112),(R Z6932 u80 80),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u71 Z328 71),Z3741,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R u100 Z1799 100),(R Z5866 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2677,Z7179,Z2677,Z2677⟩⟩,⟨⟨(R Z514 u12 12),(R Z4123 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5238,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),Z6378,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7557 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4430,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1436 76),Z5434,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2232,Z6735,Z2232,Z2232⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3606,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z4949 u120 120),Z980,Z980⟩,⟨Z1659,(R Z5722 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6964,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3787,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1127,(R Z5100 u84 84),Z1127,Z1127⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z6014 u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7298 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4178 u84 84) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1328,(R Z5304 u120 120),Z1328,Z1328⟩,⟨(R Z2053 u36 36),Z6450,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3058 121),Z7595,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4543 u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1487,(R Z5496 u120 120),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6799,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,Z4631,Z877,Z877⟩,⟨Z1555,Z5557,Z1555,Z1555⟩,⟨(R u126 Z2382 126),Z6885,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z269,Z3671,Z269,Z269⟩,⟨Z1046,(R Z5009 u120 120),Z1046,Z1046⟩,⟨(R Z1738 u36 36),(R Z5783 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2610,Z7054,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z431 65),Z3841,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,(R Z5155 u84 84),Z1186,Z1186⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R u127 (R u119 Z2868 119) 127),(R Z7412 u80 80),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z637,Z4283,Z637,Z637⟩,⟨Z1377,Z5346,Z1377,Z1377⟩,⟨(R u121 Z2125 121),(R Z6586 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7739,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3527,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,Z4702,Z915,Z915⟩,⟨Z1585,Z5609,Z1585,Z1585⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6917 u80 80),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3715,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z5048 u120 120),Z1076,Z1076⟩,⟨Z1763,(R Z5829 u120 120),Z1763,Z1763⟩,⟨(R u119 Z2656 119),(R (R Z7078 u80 80) u108 108),(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u76 Z477 76),Z4055,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5195,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1966,(R Z6306 u80 80),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7515,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z683,Z4362,Z683,Z683⟩,⟨Z1401,(R Z5405 u120 120),Z1401,Z1401⟩,⟨(R Z2188 u108 108),(R Z6694 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z4918 u84 84) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u64 Z1616 64),Z5638,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R Z6938 u80 80),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3754,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,(R Z5077 u84 84),Z1109,Z1109⟩,⟨(R u100 Z1848 100),Z5962,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2689 u36 36),Z7207,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z519,(R Z4131 u84 84),Z519,Z519⟩,⟨Z1282,Z5245,Z1282,Z1282⟩,⟨(R u71 Z2007 71),Z6394,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7576,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1458,Z5439,Z1458,Z1458⟩,⟨(R Z2237 u108 108),Z6751,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z984,Z4956,Z984,Z984⟩,⟨(R u1 Z1675 1),(R Z5740 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z6969,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),Z3800,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5113 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1874,Z6046,Z1874,Z1874⟩,⟨(R u119 Z2757 119),(R Z7302 u80 80),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4203,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1339,Z5313,Z1339,Z1339⟩,⟨(R u112 Z2058 112),Z6482,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u64 Z3088 64),Z7633,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1497 u125 125),(R Z5503 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2321 u61 61),Z6808,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z4642,Z887,Z887⟩,⟨Z1565,Z5575,Z1565,Z1565⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6889,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨Z288,Z3679,Z288,Z288⟩,⟨Z1053,Z5015,Z1053,Z1053⟩,⟨Z1744,(R Z5793 u120 120),Z1744,Z1744⟩,⟨Z2623,Z7060,Z2623,Z2623⟩⟩,⟨⟨Z447,Z3860,Z447,Z447⟩,⟨Z1197,(R (R Z5169 u84 84) u120 120),Z1197,Z1197⟩,⟨(R (R Z1945 u46 46) u54 54),Z6178,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2896 64),(R Z7438 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4302 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1387,Z5350,Z1387,Z1387⟩,⟨Z2136,(R Z6614 u108 108),Z2136,Z2136⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7748,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4714,Z926,Z926⟩,⟨Z1590,(R Z5614 u120 120),Z1590,Z1590⟩,⟨(R u112 Z2434 112),Z6921,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u7 Z315 7),Z3727,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5054 u120 120),Z1088,Z1088⟩,⟨(R Z1788 u36 36),(R Z5835 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2663,Z7096,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z481 76),Z4071,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z5205 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1972,(R Z6342 u80 80),Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z7520,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z695,Z4383,Z695,Z695⟩,⟨Z1409,(R Z5412 u120 120),Z1409,Z1409⟩,⟨Z2198,(R Z6716 u80 80),Z2198,Z2198⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z4927,Z972,Z972⟩,⟨Z1634,Z5643,Z1634,Z1634⟩,⟨(R u57 Z2512 57),(R (R Z6942 u80 80) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3775,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,(R Z5083 u84 84),Z1115,Z1115⟩,⟨(R u100 Z1856 100),Z5978,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2700 100),Z7217,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4147 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1312 u58 58),Z5275,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u71 Z2016 71),Z6414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7586,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4458 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5462,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,Z6773,Z2245,Z2245⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3635,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z988,Z4966,Z988,Z988⟩,⟨(R u65 Z1695 65),(R Z5747 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6980,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5119 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1893,Z6074,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z7322,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z602,Z4231,Z602,Z602⟩,⟨Z1349,(R Z5324 u120 120),Z1349,Z1349⟩,⟨(R u112 Z2071 112),Z6502,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3095 u58 58),Z7650,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z843 65),Z4575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1533 126),Z5515,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2330,Z6816,Z2330,Z2330⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z4682 u120 120),Z907,Z907⟩,⟨(R Z1577 u63 63),Z5582,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩⟩,⟨⟨Z292,Z3692,Z292,Z292⟩,⟨Z1060,Z5023,Z1060,Z1060⟩,⟨(R u100 Z1751 100),Z5805,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2642,(R Z7064 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R Z462 u12 12),Z3866,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1205,(R Z5181 u84 84),Z1205,Z1205⟩,⟨Z1951,Z6198,Z1951,Z1951⟩,⟨(R u57 Z2939 57),Z7494,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4307,Z653,Z653⟩,⟨Z1391,(R Z5379 u120 120),Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),Z6642,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z4723 u120 120),Z941,Z941⟩,⟨(R u127 Z1595 127),Z5620,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2440,Z6925,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z320 71),Z3735,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z1792 100),Z5858,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2670,Z7131,Z2670,Z2670⟩⟩,⟨⟨Z485,(R Z4111 u120 120),Z485,Z485⟩,⟨(R u121 Z1268 121),(R Z5219 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7539,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4411 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u76 Z1426 76),Z5421,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2210,Z6729,Z2210,Z2210⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4939,Z976,Z976⟩,⟨(R (R Z1655 u80 80) u128 128),Z5648,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6955 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1123,(R Z5089 u84 84),Z1123,Z1123⟩,⟨(R (R u100 Z1865 100) u108 108),Z5998,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2738,Z7255,Z2738,Z2738⟩⟩,⟨⟨Z545,(R Z4166 u84 84),Z545,Z545⟩,⟨Z1319,(R Z5289 u120 120),Z1319,Z1319⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6430,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z3048 121),Z7591,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4531,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1475,(R Z5478 u120 120),Z1475,Z1475⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6791 u80 80),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z995,Z4980,Z995,Z995⟩,⟨(R u65 Z1703 65),Z5759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6990,Z2590,Z2590⟩⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5124 u84 84) u120 120),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1905,Z6094,Z1905,Z1905⟩,⟨(R u126 Z2816 126),Z7330,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z621,Z4247,Z621,Z621⟩,⟨Z1363,Z5332,Z1363,Z1363⟩,⟨(R u57 Z2089 57),(R Z6518 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7689,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z1541 126),Z5519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z6835 u108 108),Z2339,Z2339⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42579 ok42579)
