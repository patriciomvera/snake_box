import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s43333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 6125039689778361270292) (lf 57349)) (node (lf 10805813393) (lf 981870489130188828) (lf 10805813393) (lf 10805813393)) (node (lf 35738356211759) (lf 8486484158687564480566) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 1103492968776024076) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3178833) (lf 7231979450987862016036) (lf 1269899)) (node (lf 57728185999399) (lf 119852807749672) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909065) (lf 963886874261880896) (lf 15503909065) (lf 15503909065)) (node (lf 62129454227497) (lf 1130500273828397082) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013723795) (lf 100059182333963) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 837764092986343468) (lf 7449468967) (lf 7449468967)) (node (lf 1695947) (lf 9150666034429723279432) (lf 1695947) (lf 1695947)) (node (lf 132507192074417) (lf 1103489672254357546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404224881745549475850) (lf 774704900767809564) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 135802505339063) (lf 8265105214304626065460) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852233) (lf 8855473108646722584676) (lf 16711852233) (lf 16711852233)) (node (lf 2007229) (lf 6789140484234552836104) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1597573) (lf 3260715) (lf 6789122477532624715798) (lf 1597573)) (node (lf 12013854883) (lf 1116978477951549468) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228129) (lf 1116992771602710582) (lf 35738356228129) (lf 35738356228129)) (node (lf 13134550210374361710628) (lf 1103473178103300116) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112710479093893) (lf 3359067) (lf 8560081977201117233194) (lf 112710479093893)) (node (lf 58827831877675) (lf 954875276826345512) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012101) (lf 1080983764853276736) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 1103483074513403936) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147990677) (lf 98965375156276) (lf 12147990677) (lf 12147990677)) (node (lf 16107577516) (lf 7896125292435443646508) (lf 16107577516) (lf 16107577516)) (node (lf 12396716473472743178256) (lf 112158642618444) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 2007267) (lf 1130507972423172152) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 774704906270769180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953558581) (lf 8855473082258443518004) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066907) (lf 1130480481410842632) (lf 122610245066907) (lf 122610245066907)) (node (lf 925793) (lf 6051198665889813790732) (lf 925793) (lf 925793)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 7231844337501482516506) (lf 2483200005)) (node (lf 125906229502117) (lf 918833285130780712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 963872583295090746) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 1130534358286712852) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3359079) (lf 8191237175415384080440) (lf 1302667)) (node (lf 24741897609229) (lf 119853881704488) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1117019159478976576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130500274499485732) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642899) (lf 1008908580441292858) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 1117009264277127252) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007253) (lf 1103492972534120516) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230797) (lf 819740902544556060) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 8486340043499488362550) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1103483072902791176) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7231979448788838760480) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 981884780365135912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840344261) (lf 954873077803057216) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1103489670912180246) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715085) (lf 3424627) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 1117019159478976552) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 8043744296414825070664) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110620845065368920025317422) (lf 1130500274633703462) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1515671) (lf 981896878281670732) (lf 1515671) (lf 1515671)) (node (lf 9002857885867424759956) (lf 1035926877187342388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761431) (lf 1080983764853407834) (lf 1761431) (lf 1761431)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 1080949679992602652) (lf 10671579287) (lf 10671579287)) (node (lf 9224227824150620029098) (lf 100064014368822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 1103464381473275916) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 7231889365801174908940) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548869) (lf 3293473) (lf 8560009907512451268628) (lf 548869)) (node (lf 1008894837821505680) (lf 9150593952646429409308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823216705583) (lf 8486511180285328752694) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 1103509461450686476) (lf 15504023779) (lf 15504023779))) (node (node (lf 24740152582149) (lf 3293521) (lf 6789167522324991524902) (lf 24740152582149)) (node (lf 57727649128485) (lf 7114063912) (lf 57727649128485) (lf 57727649128485)) (node (lf 117661570236610) (lf 116555346772032) (lf 117661570236610) (lf 117661570236610)) (node (lf 66528037642313) (lf 1130511268944838682) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 900814488306450476) (lf 35737416622121) (lf 35737416622121)) (node (lf 1958095) (lf 954875279644983372) (lf 1958095) (lf 1958095)) (node (lf 132507124990128) (lf 1103509463463952426) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10404369013426299748362) (lf 918820090991149084) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015642841239) (lf 8855419039062914973748) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 9150666049822886068324) (lf 1843401) (lf 1843401)) (node (lf 1126034063100707004) (lf 8560036922513145774088) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1335443) (lf 3457325) (lf 8560027923010472411158) (lf 1335443)) (node (lf 8338730055520019054755) (lf 963864884028997672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592289) (lf 981886979388473402) (lf 4362592289) (lf 4362592289)) (node (lf 128108474425509) (lf 1103478675661520916) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7526974222789667537028) (lf 3490139) (lf 8560172049193664806954) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1080976068271767592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012041) (lf 1035951066443415616) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621465828) (lf 1103489671583268896) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339626117) (lf 837769590141796359) (lf 99516339626117) (lf 99516339626117)) (node (lf 131953275011216) (lf 8855355984270085161004) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 8855419056655101018196) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1103503966845255736) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 810733701947621404) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524816023607) (lf 98964503085108) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 1130485978969063432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 6789149501329412243482) (lf 10000343173)) (node (lf 1026919682631049378) (lf 1008905279020367912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15235375299) (lf 8855419042361449857082) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1130491477466808342) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187857) (lf 3359083) (lf 8781560007372927746104) (lf 1187857)) (node (lf 1351106279510409228) (lf 1026943867054456872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 8456585280) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994217999302828) (lf 1130507971080994852) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615985488019) (lf 1116994971498381370) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 8855446079352376918102) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 1103509465208782916) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386137229) (lf 8412553052910864777244) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629418) (lf 837769594705231926) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 1103489669972656136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3342661) (lf 7010510435711887654948) (lf 9740205152082650513412)) (node (lf 15436406946) (lf 1116992771199516712) (lf 15436406946) (lf 15436406946)) (node (lf 125908377247941) (lf 1035937872303685696) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 1130525562327777302) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587985) (lf 3408249) (lf 11879587985) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 8456585256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990904631520952460) (lf 981894677043822664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058063) (lf 1103489671985922086) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416360585) (lf 1008926172627337306) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 98964502741044) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 1117012562812010586) (lf 14967038103) (lf 14967038103)) (node (lf 8121032761) (lf 5682263782215928414216) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579351) (lf 900805694495195164) (lf 14966579351) (lf 14966579351)) (node (lf 9224227823600260169882) (lf 8265060179407863906358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708908190) (lf 1103469879031496716) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 7010591487311040937996) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 6789149498030877360148) (lf 286731)) (node (lf 3422855203) (lf 9150611967044938924060) (lf 3422855203) (lf 3422855203)) (node (lf 11732696719070832541742) (lf 8486529194683838267446) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15504007331) (lf 1103464382010146836) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 31339370061833) (lf 918844280247222312) (lf 31339370061833) (lf 31339370061833)) (node (lf 126458200178882) (lf 1008923970718318656) (lf 126458200178882) (lf 126458200178882)) (node (lf 108807456308923179341512744) (lf 1130534358689366042) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182836931262867980292) (lf 136348770959400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 1008900880973955116) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510190665) (lf 8486511192379956658252) (lf 6510190665) (lf 6510190665)) (node (lf 974931) (lf 1130504673351368752) (lf 974931) (lf 974931))) (node (node (lf 102814874558611) (lf 1080949679992406044) (lf 102814874558611) (lf 102814874558611)) (node (lf 135801968320663) (lf 8486511179185817124916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 7010591485112017682440) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8560117995003019984918) (lf 1089541)) (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 102261695447098) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1130507970007253012) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 385041) (lf 3342687) (lf 7231979457584931782704) (lf 385041)) (node (lf 837764100167843978) (lf 1026937269984591912) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012041) (lf 123153758814272) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621449416) (lf 1103509462792863776) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1237015) (lf 918834388870463542) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 981879283881033772) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1103512762938409016) (lf 2056403) (lf 2056403))) (node (node (lf 1279039888305635340) (lf 819740898383806492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 66524279119913) (lf 837769590544482358) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 1130491476527284232) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8560027928508030550048) (lf 11074117765)) (node (lf 1368103) (lf 1080962874132037672) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1035930175990972474) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 1130494776001740822) (lf 16577798375) (lf 16577798375))) (node (node (lf 139277) (lf 3506539) (lf 8781695121958818873412) (lf 139277)) (node (lf 103915460059301) (lf 1117015860944044072) (lf 103915460059301) (lf 103915460059301)) (node (lf 927853687049044106) (lf 7896125307828606435400) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929871) (lf 1103503965503078436) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805764245) (lf 125353654517824) (lf 10805764245) (lf 10805764245)) (node (lf 11363446580124630417428) (lf 837768495193604148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 1035945570495938646) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1103509465611436106) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414157133615939732) (lf 918820090991345692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559979) (lf 963870381587300406) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451415) (lf 1103503963624030216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 8560009903114404757516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490069641) (lf 3244363) (lf 8560054952304818077732) (lf 13490069641)) (node (lf 26940786663461) (lf 1035930175722176552) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 954875276826345536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 1130534358420930582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 810742495222071340) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097415308) (lf 8486529204579442917448) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436235982) (lf 1130525563401519142) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1319049) (lf 1117015862219309152) (lf 1319049) (lf 1319049)) (node (lf 34638307680279) (lf 7822338320538517733428) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101255881) (lf 8855473106447699329120) (lf 15101255881) (lf 15101255881)) (node (lf 1121531563521933496) (lf 5903651732698609958920) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53330676293661) (lf 9150503880653881835548) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 918834387998048310) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1103473177566429196) (lf 794719) (lf 794719)) (node (lf 3195163) (lf 7231979437793722482700) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8191183112428646236180) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1080949679992946716) (lf 11476967587) (lf 11476967587)) (node (lf 12819316894) (lf 1080963973644107830) (lf 12819316894) (lf 12819316894)) (node (lf 57731139264549) (lf 1103469879568367636) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 95118293082253) (lf 3359063) (lf 8781478932684030279718) (lf 95118293082253)) (node (lf 89464347826477860678582308) (lf 1035937872303685672) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259970569) (lf 1117010363385823296) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608659657) (lf 1130494776672829472) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12147925139) (lf 981879286095626284) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491191824) (lf 1116987273641459756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396644405983100600336) (lf 1026932873683042380) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 679987) (lf 1130525564072607792) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 774704902110019612) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1008905281033994292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 131949851967594) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040449) (lf 8560117987306438590472) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 6051252716781923729434) (lf 4630585349)) (node (lf 99517413499043) (lf 94566456066088) (lf 99517413499043) (lf 99517413499043)) (node (lf 1614019) (lf 8043681238323460374586) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1103503964429336596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593105863934033926) (lf 3424613) (lf 7231979461982978293816) (lf 9961593105863934033926)) (node (lf 102266058326154) (lf 1026938369496236072) (lf 102266058326154) (lf 102266058326154)) (node (lf 58829979623499) (lf 1117018059967332416) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 1103473179177041956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1252047979033059334) (lf 102258876825611) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12148170915) (lf 9150611975841031946284) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1026937271729553492) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 136901614297269) (lf 7896044233139708969014) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 8559964867118130970636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3211583) (lf 8560081971703559094304) (lf 13221798021)) (node (lf 56628540203047) (lf 100059853537320) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342723) (lf 102263037968442) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1103483073842315286) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3342703) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 1117018059967332392) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996997) (lf 9150503904843137646664) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324327) (lf 1103512761596231716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416458903) (lf 136348770959424) (lf 12416458903) (lf 12416458903)) (node (lf 99517816152213) (lf 963869282075672628) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761491) (lf 1008926171754922074) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 1130531064717836382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829787) (lf 1008892084880932892) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 1035927976698970166) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195735) (lf 1103512759717183496) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 8560027917512914272268) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3440973) (lf 7010591500505180471332) (lf 221195)) (node (lf 31339370061863) (lf 109955995140136) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167501956) (lf 1035940071326974016) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500754985) (lf 1130493676758532122) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 810733698323546123) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 810742499382820908) (lf 3154468903) (lf 3154468903)) (node (lf 909391) (lf 1026930674659786824) (lf 909391) (lf 909391)) (node (lf 62129856913457) (lf 1130500274902138922) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 136348770959466) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 8412670159695316156468) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761481) (lf 123153758896224) (lf 1761481) (lf 1761481)) (node (lf 2056413) (lf 6493974564656153624584) (lf 2056413) (lf 2056413))) (node (node (lf 1297089473536073744) (lf 954848891365916700) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1564735) (lf 963870382929657910) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 1103483073171226636) (lf 15101321377) (lf 15101321377)) (node (lf 3375389) (lf 6789095454835348815892) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 6789122476433113088020) (lf 90117)) (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 69823350956087) (lf 981884781439172662) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1130514566540247052) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3211601) (lf 7453367401470543560740) (lf 1400971)) (node (lf 57727112241161) (lf 123151745286184) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843523) (lf 1008922871206674496) (lf 15503843523) (lf 15503843523)) (node (lf 66527500738633) (lf 1103483074110750746) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 4295294983) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 7527109346167288709164) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1080973870188331080) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856689) (lf 1130511270018580522) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404368996933625331722) (lf 810733698323644444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 101717107859607) (lf 963869283418030132) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 9150621013826612281444) (lf 1745097) (lf 1745097)) (node (lf 1941725) (lf 8560027915313891016712) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1204363) (lf 3309867) (lf 6125057705276382412822) (lf 1204363)) (node (lf 15235080355) (lf 94562295316520) (lf 15235080355) (lf 15235080355)) (node (lf 4362592313) (lf 918836583665762362) (lf 4362592313) (lf 4362592313)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552835717) (lf 3391835) (lf 8560118005998136262698) (lf 112711552835717)) (node (lf 32438747488291) (lf 981896874993221672) (lf 32438747488291) (lf 32438747488291)) (node (lf 13490495625) (lf 1117012562409111616) (lf 13490495625) (lf 13490495625)) (node (lf 132506789388489) (lf 1130504672277626912) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295474325) (lf 1026919677798285323) (lf 14295474325) (lf 14295474325)) (node (lf 131953275011216) (lf 8265060173910305767468) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728595) (lf 1080976069211586636) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1103489673193881656) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 810733699129049116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772813353) (lf 9150620987438333214772) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 1103463281693196296) (lf 122610245001371) (lf 122610245001371)) (node (lf 925761) (lf 6124985642184786214924) (lf 925761) (lf 925761)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 6125057707475405668378) (lf 4630683653)) (node (lf 125905692565637) (lf 954862082686615592) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 8265123232001670463546) (lf 1728707) (lf 1728707)) (node (lf 13208400238713586335782) (lf 1103466581167652886) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1695883) (lf 3457383) (lf 8560172056890246201400) (lf 1695883)) (node (lf 26941055082509) (lf 1080983764853276712) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 126452293746752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1103483074781839396) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282224791) (lf 102261695397895) (lf 12282224791) (lf 12282224791)) (node (lf 12550824099) (lf 1116987274044571692) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 9150566962934502342742) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007221) (lf 1130514570298343492) (lf 2007221) (lf 2007221))) (node (node (lf 88521223348365) (lf 837755296893321244) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 837769593363054646) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 1130504670667014152) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7231817308207136849932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 8781695102167609573408) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 963880277192015936) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1103492969447112726) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 126452293746728) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 1103483074916057126) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805747849) (lf 1008918476045942860) (lf 10805747849) (lf 10805747849)) (node (lf 9002839869819446395028) (lf 98963160563764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 1117012562409242714) (lf 14967038163) (lf 14967038163)) (node (lf 16577650871) (lf 5903588682303826657288) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095707) (lf 1116978477548437532) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150620029082) (lf 8265042165009354391606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 1130485979237498892) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162391) (lf 8560054939110678544396) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 6125057704176870785044) (lf 286727)) (node (lf 1335331) (lf 1008892086894460956) (lf 1335331) (lf 1335331)) (node (lf 11732417495893935570990) (lf 8855446061760190873654) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15369789635) (lf 1130531059214909452) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3342673) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 31338833158153) (lf 131948912050216) (lf 31338833158153) (lf 31338833158153)) (node (lf 126457663258818) (lf 1080980466318344256) (lf 126457663258818) (lf 126457663258818)) (node (lf 66528037642281) (lf 1130514567479771162) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 9329000488) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 918828887084367916) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 8265105227498765598796) (lf 16040845519) (lf 16040845519)) (node (lf 132507124957360) (lf 1130531061228175402) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 87421711769747) (lf 954848888546983964) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 9150566944242804670516) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 1080989263351119972) (lf 2040033) (lf 2040033)) (node (lf 8523735135) (lf 6789194527430081380360) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597587) (lf 3522861) (lf 6789149499130388987926) (lf 1597587)) (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 1008908577555349562) (lf 35737953509409) (lf 35737953509409)) (node (lf 125909316706469) (lf 1103483073708097556) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 7010591507102250238000) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 1117004865827602472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638012101) (lf 123152416636992) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 1103492970118201376) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136348821) (lf 837769595577647158) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9150566961834990714964) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1130525564609478712) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 9150395794262824747036) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136297) (lf 9150666023434607001652) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1103466580228128776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 7231952423892539605018) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1026919677798285352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 981886981804605498) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1103472078725873686) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1140957193) (lf 3391851) (lf 8560289150480558047288) (lf 1140957193)) (node (lf 97318390292645) (lf 1035951066443415592) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1117024657037197376) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 102263910547514) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 8855256909476329340980) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1008923972731666518) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1103512763743715396) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 837755299711893532) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814629402) (lf 900819985864589366) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1130511267736879112) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 6789122472035066576908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083120300038) (lf 3457353) (lf 8560036937906308562980) (lf 9740205152083120300038)) (node (lf 126456052375714) (lf 100064014286888) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907840311429) (lf 1080973869248479296) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 1103509462121775126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 792721505079361672) (lf 3449251) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8707709976289488486540) (lf 1117024657037197352) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 981894678385999944) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16108085478) (lf 1103492970520854566) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220745) (lf 119856096591962) (lf 1220745) (lf 1220745)) (node (lf 34638441930791) (lf 7822320306140008218676) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101255893) (lf 1026943867457142880) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264484920) (lf 5903624711100845686792) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14966841503) (lf 8855337961075482624028) (lf 14966841503) (lf 14966841503)) (node (lf 12685107381) (lf 8486421108292781178934) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926440472734) (lf 1130491476795719692) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 7231952416195958210572) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 7010555462912068419604) (lf 286739)) (node (lf 6644080675) (lf 1026906485403975708) (lf 6644080675) (lf 6644080675)) (node (lf 105015911309471) (lf 1026920779055136822) (lf 105015911309471) (lf 105015911309471)) (node (lf 1035953273856082082) (lf 1130485979774369812) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 81000834017453136398098442) (lf 3473749) (lf 7453313359374526644262) (lf 81000834017453136398098442)) (node (lf 57728186064937) (lf 954873077803057192) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 1026938369496236096) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 1103472079396962336) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182981046450943836164) (lf 8456044555) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446953) (lf 1026915279751872556) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583932489) (lf 1008918475173527628) (lf 7583932489) (lf 7583932489)) (node (lf 974899) (lf 1130507971886301232) (lf 974899) (lf 974899))) (node (node (lf 120407060603027) (lf 1116978477548240924) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 1008905279691817012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1080990362862747750) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040505) (lf 7231952413996934955016) (lf 1040505) (lf 1040505)))) (node (node (node (lf 872488965) (lf 3260721) (lf 8560145016600784257046) (lf 872488965)) (node (lf 55528894341157) (lf 94565113888808) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 1080966172667019322) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1103489670777962516) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647185) (lf 3514795) (lf 8560172052492199690288) (lf 647185)) (node (lf 94569476931722) (lf 1117009263874179112) (lf 94569476931722) (lf 94569476931722)) (node (lf 1663051) (lf 1035953265466703936) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130531060557086752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1252030384766599174) (lf 981884783653765174) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3691405347) (lf 8412724198492798189612) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 1008922873220038740) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 1130534360702631992) (lf 2056371) (lf 2056371))) (node (node (lf 1279038238836817932) (lf 7527091322972686172188) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023593) (lf 7379535399074901999670) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 8559955859918876213260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 6789149504627947126816) (lf 13221601413)) (node (lf 30239321546787) (lf 1116991671687872552) (lf 30239321546787) (lf 30239321546787)) (node (lf 55531042086981) (lf 8855473085556978401338) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1103475377260806166) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731785) (lf 3539307) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 123153758814248) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982156300426) (lf 8043699260418551283784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929839) (lf 1130525563267301412) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659209) (lf 9329000512) (lf 10134659209) (lf 10134659209)) (node (lf 1387137825643986964) (lf 900818886352961588) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907479) (lf 1080981566769725526) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800631) (lf 1130531063375659082) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615939724) (lf 954848888547180572) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399648939) (lf 981884780365217846) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913153249393756520526) (lf 1130525561388253192) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162383) (lf 6125057699778824273932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 109960827576452) (lf 3260747) (lf 6789194542823244169252) (lf 109960827576452)) (node (lf 31338833174565) (lf 1080966172666970152) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 981896874993221696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 1103469879971020826) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 7822230229749414133804) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1026930673317609544) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 1130531060959739942) (lf 16040902862) (lf 16040902862))) (node (node (lf 1515681) (lf 123153758814219) (lf 1515681) (lf 1515681)) (node (lf 30239992635415) (lf 9150503893848021368884) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950551) (lf 1035951068054077536) (lf 16711950551) (lf 16711950551)) (node (lf 2056411) (lf 6051225685288554807304) (lf 2056411) (lf 2056411))) (node (node (lf 1297071879269613584) (lf 918820094346887196) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12685058205) (lf 8412670160794827784246) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 1130494775330652172) (lf 6510338081) (lf 6510338081)) (node (lf 3244315) (lf 8191237151226128269324) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8560117993903508357140) (lf 1138821)) (node (lf 12013838499) (lf 1116978477548781596) (lf 12013838499) (lf 12013838499)) (node (lf 12819284126) (lf 1116992771199942710) (lf 12819284126) (lf 12819284126)) (node (lf 57731139018789) (lf 1130491477332590612) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 3408215) (lf 8560145025396877279270) (lf 112710479126669)) (node (lf 1400875) (lf 1080973869248479272) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 117656200593472) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803303) (lf 1103475377931894816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626131) (lf 1116987274916986924) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491159056) (lf 94566456229932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12396716463577138528272) (lf 8855473095452583051340) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1666396739890462770) (lf 1130531061630828592) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6862900449933387776138) (lf 8043555121041219354652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651826838) (lf 8855464075059188760628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 136347898544234) (lf 121510733439179) (lf 121510733439179)) (node (lf 991345) (lf 5534689831825006821388) (lf 991345) (lf 991345)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 6125039693076896153626) (lf 1409392645)) (node (lf 125905692565667) (lf 819754091852234792) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 8043699252721969889338) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130525562193559572) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3457381) (lf 8560145035292481929272) (lf 1187979)) (node (lf 1417261) (lf 1117010363385823272) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 125352782102592) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130494776941264932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256777044238822162438) (lf 918836587893719098) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148170899) (lf 1026915281496997932) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1035944470984310868) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 1130531062570352702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86322065875085) (lf 819740901202378780) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 1103475376321282056) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3244351) (lf 7010591498306157215776) (lf 73735)) (node (lf 88858040197222780681601030) (lf 918834384642424872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571876035) (lf 1080966173606936634) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007335) (lf 1130504671606538262) (lf 15504007335) (lf 15504007335))) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 97318390243469) (lf 125352782102568) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 918844283602698312) (lf 5167996941) (lf 5167996941)) (node (lf 61030076833871) (lf 1130534359360454692) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1319063) (lf 8456241163) (lf 1319063) (lf 1319063)) (node (lf 101716973625493) (lf 981883680853590068) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827031) (lf 1026940570264436826) (lf 1827031) (lf 1827031)) (node (lf 16712130775) (lf 1130534363252768862) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829783) (lf 1026906483658850332) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 100062672191542) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1130534357481406472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 6789149493632830849036) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3457357) (lf 7231952429390097743908) (lf 352267)) (node (lf 26940786663433) (lf 112155286831144) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794371) (lf 112157300195392) (lf 15503794371) (lf 15503794371)) (node (lf 57731273269289) (lf 1103473178505953306) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 12013707411) (lf 85769020735499) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8855473093253559795784) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 1103483075184492586) (lf 7584210993) (lf 7584210993))) (node (node (lf 50029725442067) (lf 131949851967499) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107957927) (lf 954862084163272756) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 9150666047623862812768) (lf 2040023) (lf 2040023)) (node (lf 2056381) (lf 6789122469836043321352) (lf 2056381) (lf 2056381))) (node (node (lf 10805829789) (lf 8855401011470265925660) (lf 10805829789) (lf 10805829789)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 1103486371706159116) (lf 15101304993) (lf 15101304993)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 7010483405318030360596) (lf 155653)) (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 34638576148527) (lf 981884782781349942) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 1103503963892465676) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3244369) (lf 8191264186018032074788) (lf 1663115)) (node (lf 31339370061861) (lf 125351036977192) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503909059) (lf 1026937269984591936) (lf 15503909059) (lf 15503909059)) (node (lf 66527500738601) (lf 1130504671874973722) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013756563) (lf 9328656424) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1117002667207360584) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990184) (lf 1130514568553513002) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10404369013426366930954) (lf 85766202261532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 135802102669479) (lf 9150548929844295155764) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040021) (lf 1117018059967381604) (lf 2040021) (lf 2040021)) (node (lf 1941693) (lf 6494001586253917896712) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335435) (lf 3375405) (lf 6789140491931134230550) (lf 1335435)) (node (lf 12013887651) (lf 900814488306286632) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 954865381221597242) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 1103475377126588436) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112711552966797) (lf 3440987) (lf 7231979454286396899370) (lf 112711552966797)) (node (lf 58827831894059) (lf 1008918473160097832) (lf 58827831894059) (lf 58827831894059)) (node (lf 1908937) (lf 119855223881792) (lf 1908937) (lf 1908937)) (node (lf 136904835899593) (lf 1103486373048336416) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147925125) (lf 98963160465419) (lf 12147925125) (lf 12147925125)) (node (lf 131953275011216) (lf 8412634126500250615852) (lf 131953275011216) (lf 131953275011216)) (node (lf 5839167571) (lf 1117004866230616140) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1103492971728814136) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 1035926878798266420) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 1130484879457419272) (lf 120410684874907) (lf 120410684874907)) (node (lf 794689) (lf 6272559594774731063308) (lf 794689) (lf 794689)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 6789140494130157486106) (lf 4630814725)) (node (lf 125906229436549) (lf 963869282075574312) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 8486484160886587736122) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 1130488178931875862) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695903) (lf 3506535) (lf 8781532985775163473976) (lf 1695903)) (node (lf 1351106279510458404) (lf 1117012562409111592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 131948912394304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130504672546062372) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708439) (lf 102261695397899) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 819754092523339828) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 981902374967394390) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638221) (lf 7527109337371195686940) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576050203) (lf 8855274924974350483510) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 1103486371437723656) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 6494001601647080685604) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 1026920777309929512) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377215173) (lf 1008916274136809536) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 1130514567211335702) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 131948912394280) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 963880279876485192) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332299202606) (lf 1130504672680280102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416458901) (lf 116555346771979) (lf 12416458901) (lf 12416458901)) (node (lf 9002857884217955877012) (lf 1080962874132135988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 119855224012890) (lf 14430134423) (lf 14430134423)) (node (lf 1117028512710705334) (lf 6051162634893771505672) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966579355) (lf 85770363207708) (lf 14966579355) (lf 14966579355)) (node (lf 9224227824150619963546) (lf 900819989488533558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8265145767599913156766) (lf 1103466580496564236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211543) (lf 6789194529629104635916) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 6789140490831622602772) (lf 548871)) (node (lf 2617548835) (lf 1026906484061798428) (lf 2617548835) (lf 2617548835)) (node (lf 11732696719620923932718) (lf 9150593966940080570422) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15369789603) (lf 1103512759985618956) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 8560081975002093977638) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 136347495432232) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200129730) (lf 1117009263874179136) (lf 126458200129730) (lf 126458200129730)) (node (lf 62129453998121) (lf 1130525562596212762) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801122323) (lf 131948911853575) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 954857684640202796) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302231113) (lf 981896877409255500) (lf 5302231113) (lf 5302231113)) (node (lf 132506990739632) (lf 1103512761998884906) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 102815008792731) (lf 1008892084880736284) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 981883683269722164) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040009) (lf 1117018060370149476) (lf 2040009) (lf 2040009)) (node (lf 8523735103) (lf 7231916385199915925512) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597603) (lf 3178801) (lf 8560036930209727168534) (lf 1597603)) (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543137) (lf 1026922976333267002) (lf 4362543137) (lf 4362543137)) (node (lf 130307766132901) (lf 1130504671472320532) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 7231952435987167510576) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 112158642372648) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 1080987063388209216) (lf 13490495625) (lf 13490495625)) (node (lf 1117020816129425608) (lf 1130514567882424352) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136283269) (lf 100059853537291) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 918828890439909420) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 981901275455766612) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 1103509464403476536) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 810733703289798684) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953542185) (lf 1080962875072053300) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224362949183415074970) (lf 1130488177992351752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 8560117997202043240474) (lf 13221568645)) (node (lf 1026919682161262724) (lf 1035926877187244072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1008908579568877626) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1130493676490096662) (lf 16040927463) (lf 16040927463))) (node (node (lf 2214731789) (lf 3441003) (lf 8781695115361749106744) (lf 2214731789)) (node (lf 103915728511147) (lf 123152416636968) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416439491) (lf 131949851967552) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 1103492970386636836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782210711) (lf 123151745286151) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387139475112869924) (lf 9150404814656219037748) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295802005) (lf 1026938371241181270) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 1130534361507938372) (lf 8121147447) (lf 8121147447))) (node (node (lf 6936696433977169445004) (lf 837755301054070812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814563866) (lf 918834384642506806) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 1103492968507588616) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7010483400919983849484) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9731907717) (lf 3162443) (lf 6789167521225479897124) (lf 9731907717)) (node (lf 15436529831) (lf 102258876825640) (lf 15436529831) (lf 15436529831)) (node (lf 125908377182341) (lf 1117002666804314176) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1130531059885998102) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 131949851967528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 9150593976835685220424) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235982) (lf 1130514568285077542) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1515669) (lf 1026943867054456843) (lf 1515669) (lf 1515669)) (node (lf 34638441930775) (lf 8265042163909842763828) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711868629) (lf 8855464099248444571744) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 6051198663690790535176) (lf 16712130793) (lf 16712130793))) (node (node (lf 8191210140627843104918) (lf 9150485866255372320796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 8855355989767643299894) (lf 12685107373) (lf 12685107373)) (node (lf 1004422578034032798) (lf 1103472078054785036) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 7453313345080875483148) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8560081965106489327636) (lf 548883)) (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 105015844192414) (lf 1035927976967716918) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 1103466581033435156) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 3490133) (lf 8191183122324250886182) (lf 81000834017453136398098436)) (node (lf 57727649128457) (lf 1008916274136809512) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028805) (lf 1035945568885194816) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 1130493677161185312) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10182981059645083369476) (lf 94562295316487) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 91880723694654925561987088) (lf 1035922479140831276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7584096333) (lf 1026932872340865100) (lf 7584096333) (lf 7584096333)) (node (lf 811091) (lf 1130511270421233712) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 85770363011100) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 8855446060660679245876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 1117019159881777254) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040497) (lf 7453313342881852227592) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 8560172038198548529174) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 1080958476085461032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570601027) (lf 1116994970222854202) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1103492969312894996) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 385035) (lf 3375461) (lf 8560199074089963962416) (lf 385035)) (node (lf 102266125508746) (lf 116556688949288) (lf 102266125508746) (lf 102266125508746)) (node (lf 50032947060803) (lf 125351439925312) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 1103512761327796256) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1252047976952643590) (lf 100064887128118) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12282405043) (lf 8855446056262632734764) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 8855464092651374805076) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305586188) (lf 7896026204447548293148) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11511056563710617616424) (lf 7527109351664846848054) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 6789167519026456641568) (lf 11074183301)) (node (lf 56628003282983) (lf 98964502642728) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 1035930177333149754) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1130496975025029142) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 1035953265466703912) (lf 130303739125925) (lf 130303739125925)) (node (lf 981897982089117834) (lf 8265060189303468556360) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574823) (lf 1103509463061299236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237141) (lf 131948912050187) (lf 1237141) (lf 1237141)) (node (lf 1387139475112755220) (lf 918833285130879028) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1540295950055694418) (lf 1117010363788755030) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414155484147122316) (lf 963856087936139292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399648923) (lf 1008906378532094006) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932669026382) (lf 1103509461182251016) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211535) (lf 6789140486433576091660) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3342667) (lf 7453277329477995986980) (lf 1138699)) (node (lf 22542605918217) (lf 1116994970222805032) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 1008918473160097856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243881) (lf 1130491477735243802) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 8264952087519248678956) (lf 4228259887) (lf 4228259887)) (node (lf 647243) (lf 8855464086054305038408) (lf 647243) (lf 647243)) (node (lf 1974385) (lf 1103512761730449446) (lf 1974385) (lf 1974385))) (node (node (lf 1515657) (lf 123154631475296) (lf 1515657) (lf 1515657)) (node (lf 34638307581975) (lf 918833288486420532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843415) (lf 1080987063388291168) (lf 1843415) (lf 1843415)) (node (lf 2056379) (lf 6493947543058389352456) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455658000) (lf 8855392004271011168284) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12684992669) (lf 954863185017077814) (lf 12684992669) (lf 12684992669)) (node (lf 794657) (lf 1130496974353940492) (lf 794657) (lf 794657)) (node (lf 3277083) (lf 6051225691885624573972) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8781478922788425629716) (lf 1204357)) (node (lf 15235063971) (lf 85770363551772) (lf 15235063971) (lf 15235063971)) (node (lf 105015844192414) (lf 100064014712886) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339076) (lf 1103472078591655956) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112711552868493) (lf 3473751) (lf 6789194546121779052586) (lf 112711552868493)) (node (lf 32438747504683) (lf 1117002666804314152) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477237857281671176) (lf 1008926169741606976) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 132506789404873) (lf 1130496975696117792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283283) (lf 837768490630152203) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 900814491930394668) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473472877428752) (lf 1035940072937799756) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2023669) (lf 1130534360165761072) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 8412490002516081475612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 9150611980239078457396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1117024657439916144) (lf 121510733373595) (lf 121510733373595)) (node (lf 991329) (lf 5682263784414951669772) (lf 991329) (lf 991329)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 6789122479731647971354) (lf 2483134469)) (node (lf 125906229436579) (lf 98960341893160) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 954865384040333370) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1103509461987557396) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 3506533) (lf 8781505964177399201848) (lf 1302673)) (node (lf 26941055131685) (lf 117656200593448) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 126450951569472) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1103475378200330276) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671546515) (lf 981886982677020730) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 1116987273641803820) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 116556689129556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 1103512763341062206) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186389) (lf 8855256896282189807644) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 8264979114614571089974) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 1130496974085505032) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3277119) (lf 7231952427191074488352) (lf 188423)) (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 1116994970625966138) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 1103486372377247766) (lf 16577847527) (lf 16577847527))) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (node (lf 103915728511117) (lf 126450951569448) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 9150539933640156676168) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 1103475378334548006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12416376969) (lf 9329164352) (lf 12416376969) (lf 12416376969)) (node (lf 103915996881045) (lf 1008905279020466228) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 8855473103149164445786) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 1130534363923857512) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819112095) (lf 1035913683047809052) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 1080963973643763766) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 1103463281961631756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 7231871351402665394188) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3490125) (lf 8560118002699601379364) (lf 614411)) (node (lf 57727649128487) (lf 116553870213160) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430101705) (lf 1117004865827602496) (lf 14430101705) (lf 14430101705)) (node (lf 66528037642341) (lf 1130494776270176282) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 94560953106443) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 819749694476828716) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 9150620998433449492552) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 1130504672948715562) (lf 7584210993) (lf 7584210993))) (node (node (lf 50031738724379) (lf 136347898544139) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 9150539922645040398388) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 1080987064327864416) (lf 15101239497) (lf 15101239497)) (node (lf 2007277) (lf 6125057697579801018376) (lf 2007277) (lf 2007277))) (node (node (lf 123705863954589) (lf 963856090620674076) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356244527) (lf 963870384271835190) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958095008) (lf 1130507969470382092) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 7231844334202947633172) (lf 286725)) (node (lf 15100813457) (lf 8855446047466539712540) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 8412724203990356328502) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 3260753) (lf 8560199067492894195748) (lf 1155085)) (node (lf 26940786647049) (lf 126450682822696) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909071) (lf 1035944469373550656) (lf 15503909071) (lf 15503909071)) (node (lf 57731139051561) (lf 1130507970409906202) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161240211) (lf 125353654517800) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 837764097147093036) (lf 26941189365801) (lf 26941189365801)) (node (lf 1827023) (lf 9150539935839179931724) (lf 1827023) (lf 1827023)) (node (lf 1085498367919587504) (lf 1130525563669954602) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590957988797898440714) (lf 900805692213231644) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015642841255) (lf 981883681927544884) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 125352782151780) (lf 16711950537) (lf 16711950537)) (node (lf 1810621) (lf 6789149491433807593480) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597579) (lf 3440941) (lf 7010501420816051503126) (lf 1597579)) (node (lf 15235113123) (lf 954857684640038952) (lf 15235113123) (lf 15235113123)) (node (lf 4362592305) (lf 963872580610555962) (lf 4362592305) (lf 4362592305)) (node (lf 128108474425541) (lf 1130496974890811412) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 8781505956480817807402) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1026932871938015272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646729) (lf 1026943867054456896) (lf 1646729) (lf 1646729)) (node (lf 136905372803273) (lf 1130507970812559392) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295670933) (lf 1116991672963498036) (lf 14295670933) (lf 14295670933)) (node (lf 16107577488) (lf 918828889097732140) (lf 16107577488) (lf 16107577488)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1130514569493037112) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 8412526031313100505116) (lf 18143888236565) (lf 18143888236565)) (node (lf 35737953558569) (lf 1116991671688314932) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 1103464381204840456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 8560027925209495666714) (lf 9463472261)) (node (lf 810742502000967812) (lf 981883680853491752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161633475) (lf 981886980462428218) (lf 14161633475) (lf 14161633475)) (node (lf 15638257891) (lf 1103469879702585366) (lf 15638257891) (lf 15638257891))) (node (node (lf 113260302041226) (lf 3309929) (lf 8560199078488010473528) (lf 113260302041226)) (node (lf 1351104630041640972) (lf 119855223881768) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113813212455107) (lf 136347495776320) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1103486373316771876) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905047) (lf 102263910383674) (lf 14429905047) (lf 14429905047)) (node (lf 6863008549520194945170) (lf 8264961099116549947444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 8412724221582542372950) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523817079) (lf 1130525565414785092) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506840682637) (lf 8043618171436002656284) (lf 121506840682637) (lf 121506840682637)) (node (lf 32439015923739) (lf 9150422830154240180278) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130507969201946632) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 6789149506826970382372) (lf 79791760605864921497911300)) (node (lf 12215181474) (lf 1035927976698888232) (lf 12215181474) (lf 12215181474)) (node (lf 125907571875973) (lf 1026930672914726976) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1103503964563554326) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 136347495776296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 8265123239698251857992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361574202983892762670) (lf 1130507971215212582) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1319061) (lf 117656200593415) (lf 1319061) (lf 1319061)) (node (lf 9002857885867424645268) (lf 1116991671687970868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716439) (lf 1080983765792981082) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 7527172387765978988572) (lf 12819095703) (lf 12819095703)) (node (lf 9224218816401005428890) (lf 8043699250522946633782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708973726) (lf 1130488178260787212) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227927) (lf 8560081960708442816524) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8560027921910960783380) (lf 155659)) (node (lf 2885984291) (lf 8855464061865049227292) (lf 2885984291) (lf 2885984291)) (node (lf 11732696719620923899950) (lf 1008906380545622070) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 7010591501604692099110) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 8456241192) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200178888) (lf 116556688949312) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500509225) (lf 1130531060154433562) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 131948911853579) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 981879282807078956) (lf 62125695672361) (lf 62125695672361)) (node (lf 7584096335) (lf 8412724216084984234060) (lf 7584096335) (lf 7584096335)) (node (lf 974947) (lf 1130534359763107882) (lf 974947) (lf 974947))) (node (node (lf 120407194837147) (lf 1026906483658653724) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 8412724202890844700724) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867253227720) (lf 1117019159479009382) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523604031) (lf 8560081958509419560968) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 873787397950750852) (lf 3211569) (lf 8560081966206000955414) (lf 873787397950750852)) (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362477601) (lf 1035930175722225722) (lf 4362477601) (lf 4362477601)) (node (lf 128108474179749) (lf 1103486372243030036) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8560118009296671146032) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 1008922871206674472) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595131529) (lf 1117015860944044096) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 1130525562998865952) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7822230220957683957892) (lf 100064886784054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 954857687458938924) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 8855446078252865290324) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1130531062167699512) (lf 2056419) (lf 2056419))) (node (node (lf 1279039888305635348) (lf 6863008536317934354460) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023605) (lf 1116991672091082804) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1103469878763061256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 6789140497428692369440) (lf 10000375941)) (node (lf 1026919682631049348) (lf 98963160465448) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55530505183301) (lf 1026922978078392378) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1103473178237517846) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3457387) (lf 8560199085085080240196) (lf 3288473613)) (node (lf 97318390292621) (lf 1080987063388209192) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 136347898544192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 1130514568150859812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870386419851410) (lf 123151745286155) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1387139475112869908) (lf 8264979113515059462196) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 9150621006130030886998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117288054694580748428) (lf 900805692213428252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414162721943142426) (lf 954863182198341686) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909938767) (lf 1130514566271811592) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293453) (lf 7231844329804901122060) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490004101) (lf 3195211) (lf 7231889378995314442276) (lf 13490004101)) (node (lf 126456052375714) (lf 1008908577555300392) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172896167502018) (lf 109959619084352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498665) (lf 1103512760656707606) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 136347898544168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1008916276150272072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108085454) (lf 1103503965637296166) (lf 16108085454) (lf 16108085454))) (node (node (lf 12416458889) (lf 123152416636939) (lf 12416458889) (lf 12416458889)) (node (lf 31339772698647) (lf 9150485879449511854132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 1026943868799320160) (lf 1761493) (lf 1761493)) (node (lf 16712016057) (lf 6493929528659879837704) (lf 16712016057) (lf 16712016057))) (node (node (lf 1318945) (lf 918820093004709916) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 9150503894947532996662) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1130493675819008012) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8560117989505461846028) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 7010591491709087449108) (lf 548899)) (node (lf 11208532131) (lf 1035913684658733084) (lf 11208532131) (lf 11208532131)) (node (lf 12819316918) (lf 1035927978309894198) (lf 12819316918) (lf 12819316918)) (node (lf 57731139264581) (lf 1130488178797658132) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112709673787525) (lf 3539285) (lf 8560118003799113007142) (lf 112709673787525)) (node (lf 57728185999369) (lf 1026930672914726952) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899512329) (lf 1080981565829988416) (lf 4899512329) (lf 4899512329)) (node (lf 136904835916005) (lf 1103473178908606496) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10537312403) (lf 981879282806915079) (lf 10537312403) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 94565114052652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7584096329) (lf 9150611993433217990732) (lf 7584096329) (lf 7584096329)) (node (lf 811059) (lf 1130514568956166192) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 9150593965840568942644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 1117024657037197418) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040481) (lf 8191183105831576469512) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 8781695096670051434518) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6644342851) (lf 102263037624378) (lf 6644342851) (lf 6644342851)) (node (lf 9003074083391570215076) (lf 1130514567077117972) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 3391845) (lf 8781695110963702595632) (lf 647215)) (node (lf 837764100167843978) (lf 1008923970718318632) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829040083011) (lf 1080989262411497536) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098538) (lf 1130534359092019232) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10256777044238822162438) (lf 100064014286859) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 1008900882987483180) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1130514569895690302) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 8264961085922410414108) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639157) (lf 7822257256844736544822) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 1103473177297993736) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 6789194540624220913696) (lf 13221666949)) (node (lf 56628540153895) (lf 837769590141796392) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 1080966172667363386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911075) (lf 1130500273559961622) (lf 16040911075) (lf 16040911075))) (node (node (lf 139273) (lf 3309935) (lf 139273) (lf 139273)) (node (lf 103915460059277) (lf 1080989262411497512) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 8412634141893413404744) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 1130531060825522212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805764233) (lf 136347495432203) (lf 10805764233) (lf 10805764233)) (node (lf 101716973740197) (lf 954862082686713908) (lf 101716973740197) (lf 101716973740197)) (node (lf 1540295949585891350) (lf 1008926170412744794) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986667575) (lf 1103509466953613406) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615890572) (lf 981870486714056732) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 1026920777310011446) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913288357382577635406) (lf 1130531058946473992) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244303) (lf 7231862344203410636812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3375437) (lf 8560081973902582349860) (lf 106507)) (node (lf 57727112241189) (lf 102263037575208) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 1026932871938015296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 1103472078994309146) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 778319) (lf 9150611991234194735176) (lf 778319) (lf 778319)) (node (lf 7584211049) (lf 1130534359494672422) (lf 7584211049) (lf 7584211049))) (node (node (lf 828750302433935496) (lf 1117018061242564708) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 93696104730989123407855654) (lf 8265096207105371308084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711868617) (lf 1117015860944126048) (lf 16711868617) (lf 16711868617)) (node (lf 2056429) (lf 6789095448238279049224) (lf 2056429) (lf 2056429))) (node (node (lf 10625756967207516209168) (lf 9150539909450900865052) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 851282596235411612) (lf 8265105215404137693238) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101321437) (lf 1130500272888872972) (lf 15101321437) (lf 15101321437)) (node (lf 3293467) (lf 6125012668180596998164) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 8781695095570539806740) (lf 1335429)) (node (lf 11476983971) (lf 9150666010240467468316) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228145) (lf 1080963974583681078) (lf 35738356228145) (lf 35738356228145)) (node (lf 1603338648727339044) (lf 1130493676355878932) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 95118293049477) (lf 3490135) (lf 7010555475006696325162) (lf 95118293049477)) (node (lf 58827026571307) (lf 109959619084328) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646789) (lf 119853881704512) (lf 1646789) (lf 1646789)) (node (lf 136904835915977) (lf 1130500274231050272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537312389) (lf 98960341893131) (lf 10537312389) (lf 10537312389)) (node (lf 11879678096) (lf 7822338316140471222316) (lf 11879678096) (lf 11879678096)) (node (lf 12396716473472877395984) (lf 1117004865827848268) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2056437) (lf 1103486374658949176) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515577) (lf 1026919679543509044) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 1103458883646619656) (lf 122610245066955) (lf 122610245066955)) (node (lf 991297) (lf 5903624713299868942348) (lf 991297) (lf 991297)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 99517413499013) (lf 900818886352863272) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 8043744288718243676218) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012188368994) (lf 1103512760522489876) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1695889) (lf 3539301) (lf 7453367412465659838520) (lf 1695889)) (node (lf 26941055131661) (lf 1008926169741606952) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 1080990361923141696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130496975964553252) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282159251) (lf 1008908577555300363) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1080980467258097748) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1130534361105285182) (lf 2007269) (lf 2007269))) (node (node (lf 103914386186381) (lf 9150404801462079504412) (lf 103914386186381) (lf 103914386186381)) (node (lf 136351858475188) (lf 8412553067204515938358) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 6789095450437302304780) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3309887) (lf 8560118000500578123808) (lf 319495)) (node (lf 88859811120682653817520134) (lf 963870381587218472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182403) (lf 918844280247222336) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1130507970141470742) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 1080990361923141672) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 954873080621727816) (lf 5167947789) (lf 5167947789)) (node (lf 69826438291535) (lf 1130496976098770982) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237129) (lf 963880277192015879) (lf 1237129) (lf 1237129)) (node (lf 9002857885867424759972) (lf 1026919677798383668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023639) (lf 1035947769519194202) (lf 2023639) (lf 2023639)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595743) (lf 85769021030428) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 1116992771199598646) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099727) (lf 1130484879725854732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 6789167508031340363788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155211) (lf 3539277) (lf 8781478931584518651940) (lf 1155211)) (node (lf 31338833174537) (lf 117653516058664) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843529) (lf 112158642372672) (lf 15503843529) (lf 15503843529)) (node (lf 62129454227529) (lf 1130496975293464602) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403111059) (lf 98965375057960) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 819749698637578284) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1035937873914544200) (lf 7449862223) (lf 7449862223)) (node (lf 7584161841) (lf 1130507971483648042) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738707987) (lf 136348771008632) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 954862085505450036) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 1117015861346893920) (lf 1843413) (lf 1843413)) (node (lf 2007261) (lf 6493992579054663139336) (lf 2007261) (lf 2007261))) (node (node (lf 15100813471) (lf 8855419025868775440412) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956091) (lf 8265123229802647207990) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1103489670241091596) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 6051252713483388846100) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p43333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b363ba841706d247941c68e7100ba46c475b91f302661f9c3d787d723de0a748e482cf1e1e01ec3bc877501b610640f58f5b0bfa45ec2f980b9159a0a9453751f583c610628f9c0ed01e646a474851efa35647948f88f331db647248e7828d051647ba8f8c77506fa105a8f2d1ab1db647248e78ef723ca09d413b91ef9bb63d748f6c04723cf12c403951e59dee1dd48f38f1d23da106414e91c9059e3c3c17c807b00be1dd40f58f5b22f602e43eb87af102647928f6d1b123d7036c75b51e9902a1ece3d987e90265479e8d58edb1dee08348e4807f053a1dec3bb8775060a0b9c15c802923523a4403c91e723c603648d88eb6a3cf472403f91cf09e645ec06381eb1eb5478e179805f0eea02e43eb87af082e204c1b4825aa357472414e877505a60b6c7878f1d00f60bc48c881eb03ce078c0ee8f5b1ce23a4475b917b00ba036405c87d70f5e204c8f18ef7235647968c791df86d2105a8d5c0d904f609e46ed8f3323be46aa8f1d19123920a741698f0f00f60b6c78e82f103d63d6c8bd81e71ce201740ee8eb701b202e43eb87af0fce078c74880f3042e099c8f0c3690265460e8c1880ea3bf05bc0b48eb7034e39028eec1b92375476e01a8062a3af23c440751c9a39203048c851c99c1e46c475b80cd00ee1dec3bc91d71e1e47248c881eb03ce078c7ad8e711d22074c0d480f300ba45ec8d580b905f23bdc133836902661f8c3f287a90f5a20043f881f5030606042e582a5143947268c88e0f053a46c475b802923523a440d491d71e1e1dec3bb82ed042e3bdc17c805f005a033403b8773018a07ac0f384d51eb639c47aa917b01e6164c8e451d991e61fc28ebce0f053a474c8d88eb7019a01dc15d87750ee60b2c15c8edb005200b401e91a91d2206a404687c70f521fbc20c80c503d6079c26a8f5b1ce23d548eac0f30b26060a8e9c77b0eee47463ba82eb05de472e04191caa39f1dd48b451cd85de472e10c82b8a393060c8e3c0b90fe221ce47987d4801b060c3f887f50f5a1ecc3ea88730172003425f429da3620a7248bc36908390a7648b91a31e1e3adc8c880bd03d6079c0f18f5b1ce23a448bd917f01b60a7214fc7f511aa21ca14ec0f300ba01ec3ba8773235602e414e829f18b2060462387ef0b961ea48e2c80103e946ae079805d2355470e03d82f1085603648e0c1f3017246fe8c38800a37b054c0e851bb8eea1dcc8dcc081033d45fe8bf81a900fe383a8dbc419236b02f418f51b38f521eec03151b18eea46be0ee8418a35b03cc05c91ab8fa61f543eb87a90f5a1ebc40087f10fce07d40c185c9026946a60f1915ea34f1fa446a8814a34b04cc03191998fc6460e47887ba8fbf23cc3ef4917a322466448b4919876e092248bc7731232245c8d18f0f017a07ac0f381e303ba3d6c7388e9101e6460c8bc51a38eea468604182b4a20b0214882519f8696010411a519d8fd6085412d919b8f6a205a8ccc77303d6078c7ad8e91232f164c8bc48cb91ea232a8c6c81701721ed43ed424f8eea1dcc8c642498492007c12751958eea464e1bf8416a3231dd420c518f842a096a8c6c0ff0345462e18a9189817220b48c3c8f10fa546163b980dd062a20b43d487d3017213d48bc51839d223adc8bf917b00f21dd43b9859316622c1415281830fe21eb43ea918181b602e28bfc1a5034e06a47208e0f22fb013c053517b8ee613ec8bcd11b1ea945de51b8793147145d68b88eda94531dcc51c8a2b0ba2172c5148575145945ce05e841ca2e3085c133516f842e09a28b6c5c70bf945ae3ba807322d302f420c51678f3e2c6a8b2c04d00e5458e0109161805a091a8afc7750ee6457604081a2a2b7141c2f651598eea105a8abc7750de645560628418a287450c42551538442088c39d5151828e0e628a7c09b09e120ee47a883aa2971d0c8a5514d8eaa15528a5c33506c1452610e802ea28f0fbc0909146908b23dc42251478e7a0cdc1de8360a28b1a9c382514391ee20e28a0c741066e049c1b0513f8a4e150a470c8e10e352246475889091431e1438447b98f7222842ca513d911a44ee47b88a0a27303a418f51378b2e1c6c45288eb11c144d62aa9133911a226647b8898a2631dd41f183e506860aca41ec8eb107944be2948596a25b170c04d820503a544ae11382b286ef1d4c2018376a25314942a05127803a00ac23851258436086488a5123a22a0b46041821905650ac610c82d105614476283911ca24315a42b18108a23f1104874511d8ab643ea88dc0850a02110426a5119862e445e40788f110590f9e3ba83ed07cd44563ba83e690af23c442b511389161d7c244511191aa1fa2887c48b221b191c328873aa2170fac19b835ea213030c017421d8436087439d51078a021222882c50309a9440e38291018a16031a87fc0fd0a7943f62dd84eca1f7077c2f250f989ea1472455c8f1115543de2dd84f0a1eb2c6c1f68c36a1e71dd462c50f181ce01ca257c4af00e543be0748326a1db23c444050eb823208e401750e9810a140426745e79b9e164c6e945e38bce03142f150e7848a08f401750e58d8e1cc439190e38b860fd43c450e18b861e2286fc21f0561437647488b791ea22da86dc7310e461b1c86cc5bb0f11435e25c8598a1ab198486a4531820e0672297c52f0a6200ba86ac21f04dd434e2e485290b29) (q (ReplayFast.packedGroup 6 0x487e47287bea3b71dcc88d8dce94e3017c13d91da80eb1dd48c9800d00ea495453840758eea01d403c807b1cfa3b7c0f1921ea4ab03649318e9894e30034728925500ba0a7427c82f70eea29c2934c1a503e5499e88d8eeca4cb017405c92090275498e06a926182de36e292ac0ed01e6495292fc82d0635497606e80b8a4b70d348a183caa4b323dc4255257887613c292ad1a91cf9494e062841ca4a3036406a8db0a49f331c3c98cc8a49b32f48f786d51991492e8d180d901aa3a74924c16f1b7920be40e882f062d37be15e8dee9833307460c86d51829491e47987c8a48b462418b52438ee64882920c78b1ac948fe02880a6a37b46f4917523d91e62072903d207102548ee02f92249d47141c75152399dda373c91280d5223148de0d492358172023c919c7d311e21f1a918c0cf05860c5a917c07f008e029a628c77518aa1b3c62851bd8ef61de40ab91bca45b1dec3bc8047009207523dbc0b90f6e1f72915c7d7017148a628185eca44f082c15c5225842a0972911c7750e661c9c1cc84169d471dcc751521fa2be483e01482b8a4171dd48ef5181a3ba3a7a751c5690bd9266e3b984fd0f5f446c78b424f8102093a006c00d23a6468c14e87750f5e37d48d7899a8f6701743d94b3181da03cc8d48e7e93373be4067807705ee1dd474e841708320e340f581e31caa3c1c9078e7e8f5f0a74006899b23a61dec3bc877500f60bf48c091b1082e10641b4838d03d6078c0e9921f057e482c27f8ea3019e0afc3d78e491c8a10ac598520b9d5e3a349058b31835226623d7c05d05fa01ec05c87d70f5e1f9c02e87730266004c0798b312443446c745521f9bd6378c7038de701b2017490bc4ff242d29ce57282a114e51ea602e80d5052202e43e987d70f521ebc3dd87e7243b018c0028132a437037427c91fe906b20d405c520189f2480290cc7c9105f23cc4175181853a00343ba8df7235e460290bc0f30f6548563d792138fce04ca908c05d0265460617e807b0eea3a7c20b8419019a0e340f581e31cae3c649078e809337474c8d1877b0ef21dd43b9837d2362107413380c1018a07ac0f1802d0416085c0e984d52302484474f8e811bee3b0477c8f191e2e06a42c982c11335484602e8add2356484459882bd057e37ba908c2f71d5a380c7458f4f01b2483e0d484ff235946ae3bd877903a61dcc6fa8ebf1cfe3a747828f07058606a42c9899aa303079c06091a323563952006c00d042e0a7c006829d0eea473c8c881eb03ce078c0ee841706d24602906d20901711ece3d980b8a40723943f351ef999a331436c8cbea303480c03f8acd042e09a48c0865523dd482e757842b1e5547be56e87770ee61c1c88d8ea323c210ac74e8eb31d5a1be48f751e195122a3c3678a8a9d470bdc72d8ea31d0a017407980d902664784904c7e7240f23943eb520380fe2b3410b805104d2460432a92028f671ecc3ec5203a40a480c6e182931bad48162538072a3032b7474f8e811df2395c78c82fd00ba03cc27f81330fce1ebc3eb9180a4070a4414a8f2ea4030bdc06e91ff81721bf441ac7db06321ed63da8834a3df1acc572400b85ee1dcc18a918b105a002c02e87a91caa206c88d82a91c3f1acc7324add80f201ec73f400d8eea003420c491580fe070c8be484780ba0d2c1da8133108e11ee47887e2801b00343bd877700fe2b34173829d0ef202f40f581e703c6077456e807b05fa387c48a826704d20df48f7804700e6029c0e8811708f600ba8fec0db1d3d387e7608e4d1cf23a5476980d909fe46b403f81a5034e029c0278e1e922b0a7403f8acd15ba0bf403d81dd03c6079c0f580bd0ef61ddc17389151d3e3a0472b8f1909fe47ec6df8047014e069406d91ad80ba46b28fdc05d006e034c8fcc06323e702e48c3d1870f75245614e807f159a003456e820f03ba078c0f381eb0ef61ddc17382bd053e03743b989151c92017459891c9a2363ab248ac2fd00f6472441687a90fa6206c15491e10856245458d86dd0171478672d8f2b00ba13fc05c51c985fa1bf418b4add83ba078c0f381eb0eea3be473f8e551e0e3a7417b807901e6017427f80d914e302e43eb87af0fce478420b429f86fa099a006c77b0eee01fc56682e7053a1de43b9801f005200b48d48a71232202f406281eb03ba02ac05384d503a2135c0d2800d03ce2b72006c0292352082c3bd8777159a0b9c03d82fd2392017400691f31d023c6478b80f309fe164c35984c3053e060a8fbc8d50fe947ce1438285057a2cc479381691b9d2cc617e807b0ee613f43598b31055220743d687d50172036473a85931d5d00367608e791d2a3b4c76780f301b200328f7d1ef1b7e0a2c78851ef850e0a146e151c98ef61ddc56682e70eea46ac20e837d071a396c72b82851c9946ae01491a9005a1dcc06281eb03ce135472b8e4d1c8a399473482bd0d66164c5984adda3563952538c01f0ef61ddc03f8acd05ce0a743ba9159071a09945188add14e239548e780ab09ae455403f802d0ee6135401491a9159a007c05380c7034a07ac0ee91aa95bb1ddc56e8ae90daa1c245724a718eea0a8453b86d914e128c65198a390db228c28d5ce9d1df239fc7838f0501b20bdc03c80f3001b13fc2c9800c959b1dd48f7429d8ef61ddc3ba829d239201fc8d591e5159a0b9c8f7c21f0571) (ReplayFast.packedGroup 6 0x2cfc3cc8b16a57b1dec3bb877505720bb295dcba90f322d8a95ad2b707960c6403092b525730eec3cc8cc6a56f0f2c18c8061256a0eec93e52b5849e1ccc39381770f5a0e5a426c8f510994ace02d80d303e604cc958d20310094a8e46a882086330c6470b816b254636b2957c88b10c21f42951c3191c2e0f2c5748775254610640f3816d0e661c9c742839905160a5c73c8e8f255b085c955c65504d14a8e18c8e1707961ccc393816d02aa0e5a3e7c823115e1f3a94bce791707038c16d831e86332e0c0b983191d021dec3bc810b03a22e0c1e583bb1352267c91f8e7901c601fc1b492ab1d0e4a5c1c18e45159a0c7c02e8a351cfe2b7415d87e905f6083c46a92a2a52f2e0c5748e7d252e09d40ae8daca5570c64740877b0ef2042c0e88b8307960eec4d4899f247e39e4071836906fa0dfc73e8e45063e017c1068a3505760b3c3f48e7f15ba235417c92a390420aa24d4c9df0f3e286a18cc77b0ef2042c0e88e7507962e0c1db839f15d21dd418c89a913be272c21288fd1d0e09c41be8e7c8633042c4cf8e7501b20f2c5c183b706d22ba40b081751c8a36b402e8a35050e09ec3f18e791cfa23c4028837d042e20b4743824705ea109415d831924ff1e546644b8382160f2c574877b0ef23a145c183ad076249fc0e88cc713be16140878c88a47f01fc91f52938ef61de40e889791436267c91fc0e305b648fa93fc7330e4e056c5c3d1b1072d2e0e08587330ef61c7c1b08b83174e1e4c5d44b838ee62e1c5d4857b0b162e0c2f185d11d191ede3db888aa4b7093c06281e50dde39a43c88e70a30f461c03250f3803a011c0eb81a0996b23543ec43cb87964a4494d4bf9850e39e24a9c2711d91212e3bd8779017a0764951831e87971dd41e590f30f3230c21e5c3cb17b60f2c3ba8331109632d4115841712a60e7c5fc925b16c52fe64a983bd24fd254e74389530ef61c7c3b987330eea3c845fc929306c14a8e16d81d680eb01d47704cb587961dec38f8733196a4a8c1b252a98caa09b2951c7730eea105c4a98e872527046409081a0996b212c1e58ae90e3e1cbc3bb877517f2105c5b18f211d920efc1188cb50c661a843ca8cc497f32ba41d583a3174e162c3cb8b92914723d4451484b99920f2e574871f0e5e1ddc3ba841717f23c8494983310796212c47b88390f3e4a8c1de879917520d3411582311b0e18cc3508d98a5471e646cd4c1d8f4a35e25fcc775082e1dcc1d983a718363074601857b0b162fe42f185d11e712ba69518ae8a54f1f6c05c52a59d0e093c72f52a38f322a22447c8f5111d4a86197834ea53f0cbc1e5529585723bfa948c775252a4a44879529b8eea4a6a94ec6fd18ad4a6e94a8c30a533017c3ba918f04b6489c73f52979cfa3a1c39987270eea39141ce837517864a5694a83fb080e332294acc1d07fe2f6a949c799183936663d18d98a523100c5e1528f8eee1c22946c79b1b314a2e197834ca5133cdc27e8f3ea50f02043ba82b4a50b078c20e528384160ada940c1d923b949fe3c98cc6a4fb332493bc79f1b35093e0f0824e946302043b987751461488e04087730eea00cc01a8dfd1c6228c607c81bb03412456070891483170c14911829d001a062c51c8a3124ed3cbe73f86b31d15062e1829223001a062c13c8293050a0a4475d8ef324fa36e20c5c305244600340c58ee504e209ec13e8ec51b863cbc93ed1cf24f7012c8f352238eea488c20c52799cfa09e474245e78bce36b293bc793146d492e3bb850b0e1a1bba911c18b018a079c3798661244548e679582931eb1478e17882f31dbd476e27d9266a3570a1c75d4a2b81be48ba3d6c0f92351062e182818b00ea46c43bd877906b6464406281e303d61bcc3d68a2982da07423d6c7ad018a02f40608a2b02d245f48d591db03523a646d88eaf0c9e28a414a8eb2a3b739f46d68e8d0c9e28a414a8e8ea35737cc6d08e070c9e28a414a8e0aa2fb02f4060917c94571de43b98777133e029c056802100a61354273499f933e28ac6ef81a71bcd28ae0d681a91c2d267e70d8e75035637aa0c5c17503151eb64d08793133d0d6e3ba83bb082d062e8d1818b003a46a456e87ad23621dd41ad418ba3461eb48d88775031646a456e835b8832494406286f306b609ec13e864d1bad0d6e0f591a306b628a4783435b85e6017c10a91e309e61bcc377863b0dea4464912418b8f5a46c492882f304a2017c8d187730e661cc401480230056464405e80c503ce07ac37986ef09aa18ec37a818b03c6029c56e810906b649ac51591aa86b70d6c1234a2b8ee628ac5199245097648e20c5c02300561dcc06284d500520bcc128805f0e661cc40c58add0212046c123926b145628cc92284bb24723c1247ec32f24b51eb647e827b053a468c06e81751b7a13e43d64a35826603cc0778e168dbf017c3ec881501721b7c13148fda3b60a74179805f0ee628cc47e86cf0dba446c9228a35249603640b786b31d5949d61548873817221cc40e481b91e2206a8edc775082e0eec8b3d167168537be9318def1be91eb602f829d05ee01ec05c87d50f5a207410a82a90d66476a939c77322363c12938c8e5102549be0998e54a4db03540678da0946b035492586b31b9d28c63978727147228c451986650d361b3c51a526b84e209ec6da526385860afc75f5255900a))) (q (ReplayFast.packedGroup 6 0x9441ce8179053207640f280c500b64bdc13d82751e263c6474f8ec125ca23543f4880726064c2497452f784a64bdc975c2ff23494b760608775231e096c9138e9ca34b016c90e88af102e096c009800723492f8e12981e50182016c3ba92eb25ee0bfc96e8be3243a22bc40b918f04b64c069138f06a43b016c3e187eb24394b7697592f705fe094c0ec805b01a6032c6f58a3125a6386c74e80ef23d2463a5f1d2eb25ee0bfc12980c500b62f8c46a87d9102a096c130801125b94be627f917a97c74bac97b8253049e078c399872704a20e7497c930317c629aa903d20704c12f8e129824f03c61ccc3938251073a07640f280c50ef21e442e885cb1d6e1bcc3778eb30bfa126c5fb848117c54be69758253049e078c399872704a20e743b98a60a5ef094c12781e30e661c9c128839d03b20794060805b0ee61dd49118ea71e72034c03187bb0f7e1f0447888e511aa1f8c4029303026604e460280ed0b9a4c02975c1790532078c13a828325ee4bac05e832703b209d414180d704a6093c0f187330e4e09441ce817905320794062805b25f24b9446a930926161acc983930517063b4a985c1d903ca3acc9818f5b0e023d62759ceb30e023ada984c7730eea30141ff8bbaa60f016c0ec82750506035c0bc8299018a0794129824f03c61ccc3938251073a02f419392f925ca235406087790ee61ddc359930512723d3a982c253049e078c399872704a20e740ec87730f2230148e49303900e1fa4060805b0ee61dd4099813901da1724980c1a1034a07d297cc77925f64be49608f07260a3c2a97cc7791da63b5c38093031db54bae05e832703b209d414180d704a6093c0f187330e4e09441ce81e500b61dd45d88be125d6102497c92fb26023b4c76b87910e023b6a980c1d903ca1de49608f071e164c04982c7011e1e4c0e2fe87910be6303a980d2c1018a02f419186ef05b63c3c6fa84ff0f2201dc97fc0b9081e1f6497ec8d510b94bee74e92c11d294be617f825302f20a640ec81e5018a016c97288d50fd2201c42e840f25d23abc759879125a23ada974c0c100b61dcc3ba92e8a5d7094c0bc829903b207940f180c50182016c3b987751d4e3b2406992c11dfe4b9446a87e9100e4ba609981f301da4baa129c1790532078c129837525d209ec13a82831e264bde76492571e7546fe05c91bf03f1495e9608eff018a02f406087790ee61ddc1938b830e023cfc3598f371273134c92b84d484a705e414c81d903c6093c02d87751c92397c06982ff04a64b9c13d842524b624e4203895aa4b7093c0ec8e4903c6397c21281e51cd24bbc3ba80b923161f4c15d88f1250e20b472a831b05421bd492d8c3684a7093c4258de30066079473492ef03c6397c17f81d91c92034c02d92f301721f5447987ab0fa623c43dd87c702f20a6405e80c10ee61dd40318253096e06840d2808d25eb0aec18f44b7849e076472480c501821dcc01580ed01f2135400c8e131cca12dc0d6808e9097093c0f28e6925de078c72f82ff03b23924069805b25e602e43e988f10f7628c4709803500c609d4726884b247d4bce03d80771caa4bc69698de2a5df1dcc27d92eda2363992974c1d903c6030402d87730eea0dd49118ea701a6018c3dd87bd11e223cc3e987c925d202d417982f91e263bfc94392d305720aec6fe8029011a4bae0d281a0a5d3078c0ec8ea701a6079479c805b0ee6446c79b807d09f602e2973cf1306ea395a425c24f10963932972c2f9042a01ec3ec88150172098c31d86db0de645ec7ad52e381e601ec1e2837503024adc90187f2a5c34a446184823915e208a8e5c7010dd53b063ba8ec123963be296fc21525be102c20783c50f223a3c9688e90a5bf216c42f88e5115e204c3ed826325bb02e431d84ff0de645ea96cd2d91d214b0610c92c0a5b7135476752d9878a3c3a433c8e510cd4b5e07192d31dbe0bf477b92d58e020c9a969c07f0eea0b3c15a52d18e021bba967d23301714b3610c8246a5971f5405c50ed8172147c87687d2a503034c0658e99250237ca964c0f101de39f41278e50946b1dcc3ba8a350266020407681a0a58f3be41e28f12a58b020c56652c381c60c7a960c77501060b2c15b52bfa4aa07ca14fc217053d27263ba8a1313b60ffc4e452bd80b6032c04680652573487c3e552b781e604ca95ac3c5054d49f63ce8cee996b03a465a4def8eea47d265ac1d922be00a412780810e661c9c8d8839d04d2031c59f8326975301ec1534b87996a02e259fc6e911fb1ddc382429985321e4c47e419f81021dec3bc87730eea0c7c05e80e3033e2ba68af80f903ad23f618c824f07961ccc39392b5170e0a6495c83ca90330c341878cc485330c6404083cb0ef61c7c3b987330eea4adc0ec819f036e0a645d48361077249f214cc319256e07648af802923ba1dd462c92bd049e020457483cb0e661c9c1a48def167e2e1c197877b0e661c9c3bb839f11fa0d341fc883f073a236c1288acd10320bac18280e90532031c13483270cce1ba43824def83b2457c00e802923ba0aec94382471bde44e476052bd86320204574877b0e3e1dcc399877504564afc95b81d9033e457c8ee81b700520d9495e8ba9045a2cfa95fc79315d208ac18c80810ef61c7c3b987330eea4ad40ec819f22be47740db802906ca4aec11692bd162f) (q (ReplayFast.packedGroup 6 0x484e02d92b70fd2235440a87e311e21eec3e3899b01a603149099297234a018c1808007006e488c974c25f25c718ec379529781a602f402d827505060c7c19382bb25c64a5c18092230e023c2c9608ed6a5c701e406087750416001c15c8df5259306a404652978fb201e405c8815018a1dcc3ba82630c761bcc91186db0dbe359462c817d1439488e78792c11db5484e02d92b70fd2235441088150fb201e406980c5017a085417c80b904c618ec18f86f305760aa415392e50db60f140f58f3e9337034c05e805b242601e495b87e30fd223c446a87bb0fb22054410922304f609d414183fd25a60c7c1938b8305763afc76b821505f21c0415480b904c61b6c76d43fd818a3b0410a82f90172098c4cd863b0de63c72137c1ef04a61dec3bc81d304de484c03c877b0ef207bc12981d300b6484c95b87e311e21eec3f488d5102a488c13a827b0fce23943f980f3034a0ff40c181810b264a047608f19053607ac9635281a5a62e0c7698ebf03d64b8c764522381a6031402d91a500c60bcc17c8301000e00dc760825f25a618ec3798f0ea427034c1298e1b234a0bcc17c8e8125a639fa70dc25304f609d490943fd84a6016c3b983fd11aa1fa495b922087fb07bc06987c107fa386a909d2971d010ff640a877b0ef207bc12981d30ee6446c01b80071d9e484c13d83fca427034c062805b234a097c17f83010c763cdc37991e49c371dec3bc825303a6016c031827b04ea4bcc76783fd97063c5a137c253034a034c098805b0ee639f403c80f3256e1fa43f388d511ca1f643f981810306499c03c87330e4e164c77881eb073a3b9c94883fd097602e2129c0c501821dcc39987270eea093c0f181e503b2094c97b826f1c360e749408ee71de23a6498e93211dbe4a1c15c82bb005200b40d084d5034a3bb403e9213084a4c24770930325a623546f987cd0119484e98e928103e64acc40392c911aa388c3e68a31011a37ca70dd2c5264a484c27b8e1aa42701ec03e92729c374b1413792f703b2078c02d92231dfe3a7406992e901721f5c70d88e5000a484a974d2c5018a0c0c9138f0e9c374bdc0ec92c51d3a034c0f18eff04de02f4060805b0ee61dd43e987d711e223943e388010fce04cc97480ed084a068477c81a5063e386c15d808ca447035c13792f703c6016c9828005244604cc17d920ca60b035c13792f703c6030402d87730eea4c140d0802901da04cc3f488d50fb202e417d82fd04d2198479f530583b20184997930503c64cbc99981a5264a09bc97b81790532076402d80b90fa61f5c3ec8e1b11e2239446a932d10021f9c42e82bf054204e474f8f1303ea1734208533385f60bc4789532f834a078c062805b265e035c70d80b926630bec17e92271e7d386e13792f703b2016c3e987d711e2239440087e7026603bc70d92e90f4a07d270dcdeb1462386a997c1a503b24cb415d819ea65b032c13792f703c6031402d808d257a1f2c3e4849311ca23cc3f387d5027202e42a882fb05fa3cfc330848ea64b4b1413792f703b207940f180bd0182016c3b987751e723abc78380d300f60bec99280b90fa61f5c47888e50f8e20043f392e902661094076800501de3c640d08e3b063e069451882bb011a381a992c1e50ee64caa137d2f704a607640f281e30ee60da41378ef11e723abc9628f0700f60bec8b88ed3264a47ec995d3272653446c7a75327818a13f49138f5aa64b09bc0f2836904a63bc48b88ed3258a3c1c0bc8299018a03043b9828f04ce3d6401684b709aa3d6c991c6b31e9d09be12981d903c60314060805b0ee61dd413792811dce3a648ed931d26423b7c94382b9057600a401682190342135475d81a51dda01f499188f30f9202346f992d31dc2109417a828723154c8e3ea8803017210040f9532184a64c748ed81e31dce4a040bc8299018a016c03d82fb01721f4c47887bb25e63bb43598ef70de61934779931f8936019298ec033006a37cc5188e22a637016c01c849900c9476e3b991da84df13dc137531986063c3a98bc0d701714c56212831aa6173cdc1b68f2684df0da4137930b22e24c4e3b9911b1d9d4c4696291711d7d4c2e137930aa61f1dcc986d11b1e6d4c2e962836925ee07640f180c501821dcc133826d005a13547568f371e0a01ec17d91fb051e19547a9426fa58a0da497b8179053207640f1807d04de1acc77f8e9d060645c475f9307a3f60a3c13686551e1509be1b49307261609bc330917586d245d2137c0c504de1bcc10b8edaa61701f496292f703b2078c06292271e7e3adc78782fb23f54c1e133826d042e198476d8655051e3d7297bc25302f20a641278e51258a39549798e650d66496c73852f38ee6446a92dc0c5244f19843794be38be6147a425c0bd0f221b9437a8326896f031432786f284a705e414c81d903ca078c12780c50182016c3b987330e4e1dd4128839d04a62f8c7248e5f1cd2034c17f92ef24b64bcc42580b91bc61f4c3ea87d7006623c447988e50f8e1eac409922704ea39349608e55042a12dc13181a10c760694379808d1ce20a843c88bc8a44f03043ba918f04b6489c72a525b849e078c5f18e5f05fe076472480d304a61ccc3938251073a05e414c805b1cae09ec212892d24b52f8e0ec806117c64bdc982c0d324a23a7a97bcbe304a6093c0f187330e4e) (ReplayFast.packedGroup 6 0x2f402d827b04ea0a0c74f92fb242e456247ac26f04a624dc92b88f51d0e46c473a525783be07ac75348f580f224dc711826f017a016c3ba932511ea09ec13a8283154646c420b8e9f25f6485e1b4832701ae0be490b8eb2954702f402d92951e263b2479d831f064e4b045c1870124ae0aec77f8dfd1e7e0be406584ff24e923d6098826f126e4c9471180c501821de43b987330e4e1ddc3ba932f073a4cb447a82f305f24b9c77f82b925a600b46fe84d509da3cdc26d8593154523d694a80f300f2031402d877301ae13dc05c87d30faa1f5c47888f311ca1eec3d587f110de204c12e863b22363cdc2c98183034a23d42188009266b122c249806691eb02f4060805b003212fc018803309ae02a46fe48df91ea237c38d532da52a016c99a932d04b54cd606280c10ef21dcc3bb877505e60be47898eff05724b4c0168dfd09aa13b479b84db14b54cbe711826f0ef21dcc3bb87752362105c1b492f31d5a164c96e82f305f23a7c74e92d31bd613b426d8aa2a5bb016c96e932d902e22bc3f592b6a64b3ce48d88eae926f388c137813104a61ccc39383f906ea0e7449b8e1b26064c14990c77514d64c261ff8a56a60b01e417f80bd00b609ec13a82831e323b4c7ac831f064e4b045c1870105763c1c7038f5b042a0f1406584f910e60a9a981c07906ea0bfc05e805b03be4adc3f488d5102a208496e827b04ea3a7c97d831f042a0f14972c2bb054d4b2647287e7256d386e74681df1ce924de948837526120bfc12980c50eea4b2449b879107fe17447488bb90de619342408e8f09362eca49bc2530182016c3b98777126e4b942e485cf181e446c06b8e8b017212e43eb8bf111ca43f44098e1b25314b9649b825300b61de43b9877722363a2c27d84b917e2035c05c92650fae004c472881304b6386c27652c987f204c412985c703da4c2490983ff02fa07ec4e052138eea2f242e581ff1779388e137813104a61dcc39987271cfa3a648d881df073a3b9c77892131c46499e3b9877526120fec2018c4aa42709bc74c81df1de204c48d88ee70e661c9c1ce82531cfa031406087730eea484c76f82b9005a1354776859324871dcc3ba8bd3194a101c614521384de3a640ef8ef123623b9c1298e7d0ee61dd41e28c291c47164c93343fd8b263292137c77507fa477c13783fd1c4607ac77882531cfa034c02d92b70fc623c4400920b8be607e2711d20b03d6034c12980c500b64a5c981829924263a0473c92c11cfe4b9446a8807259207ca3dfc05b04ea00dc03143fd84de034c129805b0f7e388c94b83fd1d0e3c4c07992b725661f8c0d281a911e24a046fe87bb00ca48fc01b8ec887fb1efc711929704de034c17f91a505060ff4981825301821dd415a80bd05323a047478e7f06461c0474886b324850ff671187bf01a60bfc8d28275252e09bc0f782530ef61de49818e811cf20b6c0e983fca60703cc95992c9834a0ff2711c7bf03de04c412981ed04de034c02d8e7d1dce03cc95b92c925661f9c6f981a5034e2394711885b22fa4c0c76f92f785f624e61e2840a8f7f07bc098825303da09bc3df8e7d1dce0db4772893925ed4c0e15d805b25a60b4c7708ebb05ea0a1c01b831500c6487c41852f7a59237cc1298e7d04de034c060805b0eea07cc5148807080a0f1446a8edf10660ae415a92d304320aec7708ebb050e0c52964c2531cfa01e413780d30182016c3ba81a903e628a440383c511aa3b7c3e682b5057600cc0464a2981e601e496481808f7f1efc12983751d0e01e494a80d3026202f4060805b25024bdc0188033006e00e46fe8ec91e6a029c054923f0576138c9738f3704f60bcc27a918a84df034c0988253017a030402d877504de0da420b8a2906ea3a1c03c87bf25024a5497b8031006600dc01c8dfd1d923cd4054923f09c64b9c79b827b05e613d48f9806aa5ef094c74380f300f2034c06280c100b61dcc03287bb11e21e9c3f18019026a10c42a884d51e6e10cc79a92d7893e122294ac0c10eea082c10a9294a50307bc098825303da156c97b47bf84a61dd41b4841706ea3a1c07980d300b6069496b81f5100a23943df87e7250204d42a892f78926031424b8f3525d310e424452d783de094c3ba8369082e04c40f687730bde156c2f152818ef61de40f7825303a606943ba8369082e0dd4743813103da171c069805b00ca01ac01b827b25024b9a964c7730fe61fc447288f30fce200c09a91e383ea15442f785e294531dd41378369082e07bc129877b0ef23b9c1b683fb08063b9451482531cfa1dd44e68939834e05b4711426f81a604c412980bd00b609bc1fe8e7d00f24adc3f187e911e223543e387bb0fb224e405c91e31d7600dc031828f050e3bcc770831f25ae0aec9648df2a3c7034c05e80c100b64ba40318031006637cc91f80a71dc20b4c8f152e984a639f403c80d3017a0c24770923f063e37cc15d899b80664b2249cc7730e661c9c8ed8ef103d60e747739309252212ec93343fd81a6094c06280bd01821de43b9877713364a5c1fe8e810532484c73c92c11cfe0be48d28283064e3a3c3808e9112723cba909c0d304a6031402d8275041a469490e8301115e3a4440b92e887fb4a5c4cd80d300b601e495b87e30fd223c446a87bb0fb220549098df707fa00cc13a8062a52f034c13d82f32349)))) (q (q (ReplayFast.packedGroup 6 0x2e43e988f10f76266c78782b904321efc76d499b84a63a4403c805b22f602e43ea88f3103a1fc405e8773078a085415382bb22fe465c0c243fd81ae2a8c0f386db04a61dcc1fe8ef11e723a344cd8f07078a493427e9328a49b266c783821504a63a3403c805b0ee602e43ea88f3103a0ab435993289337094c7468079018a030402d87730eea0ae4016820b043213547698f4f04ea00dc27e92f087fb035c55181db03ce1dcc4cd92d125e64b7c9268e991dce3bb4770879107f9493697d924d04f609d476052fb83ce076c06087730eea082c106929505723b043c88e9d1e0a0ff621283fca49b13fc02d807901721f6446a88ad0fae239440987d311e220b40f381db1c46096c1b492ff0f224bec9268ead0b26499a97fc63b09fe031406087751e6e3bfc789859305720ad401682bb09220c5c2a886d50bad4bee3c8924d084a4bec933524d80f213fc3b98ca5249a4bee2c98f16a5e72a8c0f381db09fe094c06087751cfa3a1c73a8e811cfe1e4413d84250572256c105924ca5a32a8c0f381db133613fc129807b25a239f47438e751d02085413d84252499266e27f80d704a61dcc4cd82991cfa4bcc88d8f2ea5e7094c06280c100b61dd415c92d3258200b41058de71cf201dc019827525e302e4977ce230fa618ec47887bb2669266e27f80d71546076c02d807901721f4c47887bb25a2266c74c87bf25f5266e27f80d700b601e405c92d125be1f6446a88ad0fa623c43e38aa303ce03043ba92ef0f224bb42c98f05056a4b4c15d899b1c054bbe03c80c10eea3bfc15a92d30576266c6fe52ed8be6175296fc0c501821dcc3ba84b309aa00b415c9272a5a3035c3b98aa303ce076c27f805b00f202e43ec88d510ba446c96852dd8be63132968c773157e490449b8f36a4831e441e2842908192afe3b98775157e3a9a8cec6b3188d2afe75683c50d66164c6234aa38db609bc12980c100b61dd47228e511cd201e447a92ef1546395415c802d0432393413a8abf1ce20c048ce8e2301aa032c9788e56a33b031431d863d1cda12942454abf84de094c72286db1cd2030406287730eea2a8c72a82b9005a135473285931ca20864726827525de23d403c805b0ef21bcc31d80d71c460bfc72f91b11c9217f42f98abe9c47463412e4aa384de1b6c73492ef1ca223d41298e4500f2031402d82f9154639c4379863b1c46097440b88af0fb64c5a711c27b0506395c4968e6c954709bc36d8e6904a639143b992f31cca24de2c986df8d66490236dc26f03d2394436d827b1cae0a0c736892d04a639140f58e5f04ea39349608e55078a23d403c82ff03be3924069805b0dbe39c43b982ad103a23cc88d87d51cca13f405c46df83d209bc72886db04f6395c1418e6d125a39c413a8e4d258239543b986de925b031496846df8d664bb236dc26f03d2394447a82531c8a01e40f58e5f05fe077c72480d3018a016c3b986db0dbe39c4379863b04ba205c88d88af1cca1f6c407c4f501711b7e47a82531c8a01e417f80d300b61b7c40b88af0fb613e405c46df85fe1dd412d83fb080629da36dc26f03d2394447a82531c8a01e40f58e5f05fe077c72480d30e661c9c1ce80c500b61dcc36f825d0c761b6c3798e571ce2446c73284fd01721f4c3ea88f111e61f1c40e880f1caa0f1435982ac8db723d41298e4500f239240698e5f00b64a6c90b8e710db6493247ac0c10eea082c10a82b91ca91b7e0f4826f03be392406982531c8a01e472881eb1cbe0bfc02d8817115e1f6c05c877322361b7a407c25303d2391403c81df1c92034c0608775056a4b4c15d899b1bc51b7e27a8e6484df1ccc393813104de388c47a893707f20dd41ce86df101e24b496e80cb25be0dd417f83f90262094c02d81ed15463c6470392d3256e46747834aa381e60dd417f80c50182016c3ba8aa3078a4bac130825b0c76082c37982b91e1e1e445f052eb902e204c45788e50fd6216c09d840f0ba2490a96ec3750dbe4baa909c77309fa4722496c26f1c4623d449b837502621ccc39383f9073a1b7c40782ff00b60354496921325be4b747ad52df86ea1b7c981880ea5bb01e417f877525ba3c1c1e28a56a5bb031406087730eea0ae415a802d057613548c584fd1e9d484e02d82ff06ea1b7c06a892d101e01e412980c125ba2a8c909879109fe4bfa909c775230a4b6488bc2bb056924b606286f30dde18ec37a911704c1203e17f8253018a030470d9299102e203c40988af11e223943ed87c3105a216c20787911d221bbc37a892d1d02035418d492d818a1bbc129805b0e023a3c06b84f7093602e400180668dbf0dd417f8253018a016c13d827505061b7c70d8e811cf24b0406b892d25be39fa36fc27504f60dd417f80c500b61dd403c92131d3e035c97d8215078a2f24205885b10ba239446a88130dbe098c9718eb6a4270dd40ef93051546490c5f0817d0b9626c40fe8bd49d8b3bf49608ec495471dcc3ba9213177524de711826f04a6495c99289371d0e01e4996827b04ea0a0c551532d84a624dc743826f24ae4c9447a877322363cdc2c98a80a49b0c0402d80d501721f4c3eb88f111ca20b4409831b04ba1bd4366863b2499485e17980c50de61bbc31d86f504ba445e88b831a926f09bc92b93251c46094c8d88e75126e4cba8acc2b91d3924de1298e7500f2) (q (ReplayFast.packedGroup 6 0x1dcc05c87d50fb223cc46a881d10ba496c55f8f5b1c5b3abc88d81a703523d3c71d8e070d6645f415d82aa957f4c6417d83c50ee6164c8bc8791081a38b488d8abe9c5b069c210816102aa38b28bcc77322f1496e92d826ea6331dcc79c911b0b263cda98bd2730b263c1a989c5f303e94c4677f82fd1e7d478e8ed91e325fd477e8ef92b6a61f0a2c8fd530580b6396c6f1923f1c9a00dc1458062a6071e44208530184a609bc9628add054e0aac1078edb0d664c4a976c79125d94b6e96d81809c4f3a740d38e26a5b7004c15382bb25b54b9672a8de31c9a45f410792e4a5ff016c09a52f1818a02f4060877309a602a470185931c0d4b6e8da800aa59309bc962825325670a648f0cf2f1d21131635984c4a2f7094c13792c51cfe016c8bd51c984de4b1474e82531cfe016c3bd87791bea074c0d491751e0e45ee0f48e55256e28a41fd81f2a2eb1dcc3c885931401456617d9318a1db0da41334e1b8aa22fe6079813494e717cc8764937a4ae3ce40ee8eae8db7487c442400b84de031400586db1e26489c00646db84de4b140058ef904a63a041e280c50ee61dd488d8f17244e3c74368c6b30f1a316225bc2fb078a005400b8189097a0ab2005c26f018a1ddc00584b70ddd002e368825304de4b143b9800d0016495c7438f3f1dfe3ce449b930e80171b6c13792c5001a0ff436882530eea45d442d800b1cea3a741e28c3718621acc539485b89fa216a005c1df0da209bc00692c507fa1b6c8ba825315ba016c05c87d30fb223c446a882d10ba002c3c88e1b1e0e0f14205836922e24564769400b84a609bc9628add001a0ff402d80b90fb2235442e86db081e0da420687d311e21eec0ed86d122ea002c9888037050e018a005c25304de4b1456e83c505320a848b88bf9001545d6129826f258a2b7402d8eb71e1e4b640ef8f5b22f602e43e987d911e22354416885d081645d48acc287057a0c5236dc25304de1b4400684270db529ce3b987911466077c8e44a338ee64ca242dc773242613fc0ef93288db74b143b992571d0e3cfc77f8f39261e1acc2c986d78f323592368c26f258a0314060877b0ee61ddc8ac86ef001a29cc8f086d1084a0c4c79f8eff0df23cec36b802d042e13541738f370d6628ca36bd2ab04dd1b468ac826f018a1bbc006877b14e6478496283fd04a62b7402d87770eea1b5c3688e911e1e2a8c1738217230a09bc962825325b23a4402d829104ce3ccc1b48383081639c4964885a8da3094c13792c515ba0314060805b0ee61b448c582870db6099c988929b005a085c35992da8db7094c13792c515ba016c36880b90fb2235442e87d311e220043b98369081e102c3678319193e05f40f946d784a609bc9628add00b63a1c79f86d10172462c3eb828705221b6a368c6d10dae33228f0c0c50dde0c4418792b323c23cfa959c30f06221dd4536830f06220314377825304de4b148f092d894e709bc06291590dde003496282530ee61dd49788a73199a32846198cc505423c3c73f8eff0f2205fc0be84071e0e07a49598e5494e74b143ba8425061a29cc77f52f184de4b1406291590dde00341fe825300b64bc456e8775106a33346198cc50dba4b6479f52f1884a3cfc27c842b084a094c743826f258a2b7402d924501720a1c3eb86db9d921b6c47291711cbe1f9c1b492b6a2b31ddc8ac8708a3b73ce40f48e5ea2b309bc3bb84b69d771f4c05c4aa3884a0f1458044b7896e1c3236dcec91e420e0c8b843fda6660bd477f426f84a60314060805b0ef21dd436d8aa303ce076c1fe86ef0dea3aec1378e7d1d323b9c77891db00f2034c8ac8ee1084a20d415d82b51dbe17f41e285f31855456655181db04de3a6406982531cfa01e475d805b0db63bc48ed80b90fa623c444080c507fa1bbc37a892d1de617cc24d851e84df3aec06283fd0de618ec55181db0db6094c02d826f1d1a3abc03c80d325e2456497dc77325e7446c27a8f4ea5e309bc1fe86db04f60a0c78c892d1eb1456605c87d711ca204c06087751c464894980426f9d7603141fe86f30c762a8c0ed82530182016c3b9877504de456473a80d3249a4b4415c802d04161354711807d1d154b4656e8e7f042a388a926c77309f648828acc26f1d7603141fe86f30c762a8c0ed805b0ee601e4926915901ae388c27d91c8a2b303043ba820b042a4562926c07904de3aec06283fd0de618ec060805b0eea034c926820b000e085415c927309f647e28d9d1b30fa5493627b8e2284df09bc13d82750506094c1fe92df1546076c36580c50dde493496852df9d0224b474752d19d663a7a926c0c507fa1bcc55181db0db649343268f1aa49b1de43b98775125a3b5c2fe911b258217cc7a98f0b0b26465e1e28c4284df3aec06283fd0de618ec55181db03ce1b6c137805b254a3a9c94a8f3900f2034c27b8e2304f60a0c789892d1e753aee1fe8aa303b6079c36d826f04a61dec3bc8ebb05fe0bcc17c92a51d4e3ce477f8f13125a4b4c79d81d31bfa17f414191969d770ff455181db03ce1b6c129877b0ef239f474c8ee71de20bec17a8edf1dc224b496992c11de6074c6f98ebb0bfa0a3c8cbc1a90be626321fecaa303ce0ff44cdc99b06020c0c773499b9dee0bfc79f43fd81ae2a8c0ed81e70db6094c060805b0eea0ff477b8e911d6e3cfc7ad917b00f2) (ReplayFast.packedGroup 6 0x142492d8f070de618ec55f8f4f09ea035c03c805b244e19347788f5905f208541418e22a4b71bbc37a8abf01ae01e4005805b0eea020c56682b505723bc415d8219018e3b4c18e82751e320bcc922425380b61dd456682b91de2086417f82531da5489606a80cb1bed05fe0bf80b8a3e3220428d51ad884e0c6a55fc77322362afc8d649418be625028f1ce0305d62a8e15f8aa2957f1dcc55f82fb2236164c03c805b01ae13dc05c87d711ca204c28486f30c76489c3268eed1ea60a0c912517d800a019255fc59300f22afc8be9272957f1dd47828083159a0ae41058219157d46b62c991aca3bf3ce48c8c00b2321472631d85090de546b6005877522ff106479b517d8eea020c15c802d0ee6141426a4abf80b63bb4767850901ae13dc17f82750de618ec711426f81c2031a129c0b904ea00dc0bfc7d7243e019a005c0d704de03143b9800b2236489c964400b84a609bc9628add018a016c0bf800b03b607740ef8e1f264a02e43ea87d911e623543f8881d10de22b4913877322362afc5148b3101e606241e2917b9e7238de36f8f36945339c45148f3e957f1dcc77f8f071e1e1e442ea87a5194928a607983c50311002e0bf825304de4b1456e80c500b61dcc3ba800b03d607a470f925b157e446c71b917b0fe223cc3ea80b923924a241e28c4b188e28a436e8eb6a2f7060c0c280f3078a397a71bc0c504de07ac70f8253258a2b7402d8e3722f602e255fd25b001607ac0bf87730eea069455f917f22364a241e28c4b188e1b748be517f834a2afc92d80c504de002c0f58e1f03d205fc12992c515ba02f402d877301721f4c3ea88f111e61eec3f8881d10de45fc88d8b3101e606241e28ea71e6e4a042628e2d80120192598ce5f1cca12dc2624abfa4b60314137800b03d6387c0f492c51c6e38b2005c17f04a609bc9628add018a016c3ba925b157e387c0f3829d05fa3954598800b03061fcc47287e723bd002e13792c5157e496c0628e1f053a0bf474e81e71caa002c8f88efd00b61dd40d281a91bea48fc75f80370516018c3dd88f10fc6477a55fd25b04de4c940bf8253258a2b7402d877301721f5447987f110de2afc8f881e7053a46b40c1801501e6395488d9290a35b094c13792c515ba016c05c87d511e621bc0bf800b0ee646b488d91e3002a03cc948c4c51cc9478e3b9911b001646b4129826f258a2b7402d80b90fae23943f387d511e621bc3e988f10f7605fc9488e491d5a131409a855123c54a463b9911b034a094c13792c515ba016c05c87d711ca1f9c3ea88f310de1f4c47887bb02fe002c0d4930525fe15448f184c51e4e380c91f930f1d9d478e062805b08620024244849300c946b60d2825304de4b1456e8e9d1caa3bf40d48df5247e4c3c75f4abf8fb2235445687d511e621bc40e87f115ba1dcc55f8185030600548d683c51e7e446c2628f36a35b1f6446a88ad1dfe3a7478392ed1e1d2afe05e80c10ee6069455f917f235a3a9c88d81a703523cdc7188dfd0d66013c26184d7015146b63b98775078a312c623911b0f224c8a8bfceb71e7e45fc1e282bb0312004c1534abf8ee63bfc74e8f071e1e1e442ea81f119491f763ee80b882ff094c13792c515ba031402d877302fe07740ef93191c3e4c5c99280b90fb21f6c46a88af10ba235c92d911b05560f143688f4f0f22103420883690f4609b431d86e48da30f143ba86d090b739a42c98e6485573d6c2c9917882ff09bc0628773157e07ac0f482ab1c3e05fc8d6911b244e4a241e291c91452216a8e4ce7109fa3992514c05b145146b696292271c6d387e99892c51dfe489c8ac417f85562afc0f4825304de4b1456e80c500b61dcc05c87d511e61fc440e911b244e45ec0bf8181002603cc1568e1f1ce105fe55f82ab22f61f5c47287e70fa623c440081eb0b8e1dcc0bf83c523c63a9a8bdc7d711ca1f9c3e988f1100207ac13792c51dfe45ec74e42ab8556496c8d6485b90b63ada8d6c4f922fb13d48bc4e37a4e613f478742ab957e07ac13792c524b60aac709d15926210aae55f81eb03d2496c0be81a504a609bc9628add017a030402d877301721f4c3ea87d711e223cc47287bb10021fc440e886f0fce38b488d8e131d6e495c75684b70d66130415584d701160aec0568dea9c2705ec0be81a503d207ac005825304de4b1456e805b0ee6069c0d48e1325fe4adc2a883690bc617bc0fc8e3722fa1acc2148f36a2fb094c13792c515ba016c1569291000e4a040324e3788523cfa709ce131bc648fc9724e2d84a609bc9628add00b602e43eb88e50fce1f4c478880100163bfc9398e9d1caa3c3c8e4923f256e3afc1b49306957f094c13792c515ba016c3ba9317264a2afc0f6925b053a0bf405c87d711ca1f9c71691df1cd138b6716826f258a4c5c1298abf03da496c14e82fd264a2b743b9859322363ab48d68e649c5b094c13792c515ba4c9402d9317157e07b492d829d05fa02e43ea88f3103a1dcc0d2817d1c5a05f40d2825304de4b1456e800b264a016c98b8abf03da496c14e82fd01721f54479881d0ee6164c88d8ead034e06a471b8e03247e45f415d9300957f09bc99292c5262e094c56e805b03ce4c641e282fb01722afc3ea88f30fe2207496d5325818a1dcc91392f926552afe0d2826f258a4c5c0f3931905f60f141298add00b6))) (q (ReplayFast.packedGroup 6 0x1ae02d806a854b1de40f785f30bfa1dcc3ba8c431ab2355c15284091dfd094e00587750832094a8c7d207017145f617c918e9d8b06a48ba4e27878a1e3c62545d791e621ba129c25300161dcc2eb84b49c17020c0634c39810a134a514c3c51279175e283825382f601e402d877304a61b7c2eb8ee722363cdc514899b053a02e43e987d50fae23c447988e50f761fc443787e7267e10c400a8e27092612242a88561026a397a514c00b0dde1bcc37a8701268618ec79d8eff09360be476b46df8ee613dc97945d784a605ec03c800b00b61dcc36f899b01721f6446a88ad0bae3bc477b879112d617542f98e9901d2031a2ebc773223601e402d80b90faa23cc437817b0eea30e42eb8ec5078a312c705807902f61f5447987f1232e056c5144ec58fb2235445687d511e621bc0bd80792676488a2ebc49300f2016c05c87d911aa22b43eb88e510261f5447987f102f610c400a8017091612240c4863b0aa20f141318e23081a488c1b582750bae3b140b08e6898731f5447987f10fa623c43dd817b00f2016c99a8c39078a3c0e8be81889c17131499e4c398ee6446c3ec88d5115a1f54479886f02f601e4005922326721e442ea8ceb18724a049a184bf0a2a359a61cd273097e127c26c8f028dbf05ec03c800b00b61dcc3ba86ef0de6446c37a87010c764d0c36f8e0b1de23bcc76f849b05f60f1405c8c4b18721f4c24088f1187e22042e6851e9c1705ec03c800b00b61dcc3ba82ff01721f54479886f1dae126c7a98f0b097e136c1e28e0b127a038c0634ed780b602e43e988f11102146c8c3828304ea3d4c76b84db1706382a8c3c05b01721f4c47887bb00ce001c71146df80f2016c00486df1de6126c76f918705f602e29a1c77501060ad49a0c31d018d461e02d91868dbf005c03c805b05fe02e471187d5050609d44798f531dae1fc440e84b725823c2a129c17b00f2016c3b980c309e6094c79c911b0a123cdc4cd829d01721f4c3ea88f111e61f1c437933f00124d0436f8efea6831dd496982b51bfa0aec26d8090a67f131425f8eff09b64b4c6fe4e278ee6446c79b817b00f2016c3bc87770862002400a843300ce060c79a828304ea069479d8ec9094218bc02c923f09da11ca129c4f302f601e402d87730eea14244cd80b90faa1f6447988d510de22b488d8253266e389c99d83c5098a312c99ec7911e9d4cee3bc87730eee4ce43c885d50a2212fc686927325a613b299ccf4f1e0e12fc96984db1c0d389e02d817b0a1213cc03c899b01724cdc00587d511e61fc43ec88d5115a4ce412984930fae23944098431002a005c0c48e270aa2123431d826306d20fec9214e2789e610342eb8e690ac2056c71353378faa23cc40e87f100f245e491184b7266d4ce62798ef10be23bda129c77322361f6446a88ad0faa23cc43784f302f64cd499b82530be31e442f885d484a713cc061817b00f2094a99bc7d511e621bc3f884f3017e030c0bd807922f2488c25f83c509ae136426d81851e9a383c0d280530151094e1298f4f098a3c1a2ebc7910bad4cd63e988f10f7638b28cbc7790bfa05ec3b987751eb63adc91185f3232d4cc66fe92d31dfd389e39987271c4e053c0b083949c4f030c03c8775005203b407b82b90312060c1e28e26a65f02e49048134a5db1dcc00584b498a71ddc976417b8ee605ec0058c5309694cb61c6841ca6571dcc62cc08509a9314e283817a98a3314462c86d518ad31463ba8c5118a54ca617b83011dc14c961ba93238d662f0a988cf0f25a6383a987c77709f24bb48bc5307892e1462982c42518614c063b9800b0a0e17b42a8805b17f23a8c738440d80f21032977c0bf063d38b602d8e2ca5db1bbc379864f0e19273e21289ce9c37002c02d87731d46141c7288e1b0bd94b9602d92e70272395a96ec77325b7141c25a52c9860601e400587731dbe3a8c2838e550bda03cc1ba855124c9488e3e988f10f763c3c0418acd1dee1efc911529184f6496e1ba91a4a3bf0bd417f8ee0957f002c55f51ad8eee1bbc379864d0e192afe3b986fb8a1612d62ad85ec881b03cc1ba926482f71dcc88d80d7081a3d3c8ef8abf081a3d6c0bd92c50da23c1a0bdcabf081a3d6c27e807900b60c0c05c87d511e62074778817b1e0e1acc1e28215055905ee2068ef1157e3d6c27e807900b60c0c05c817b1e3209ec37d830301721f4c47891ac82f7020c3ea88f30f561f4c47887c7081a01e402d877525a60ad415c8e070576082c019917f011a12d40bd8018a48302fc1934f3f8876038c278429d853a3cfa206c773223610328bfc033012110362c980d7157e3d5497c807900b6496c9408f0505fa02e43ec88d510ba10324a5c7790eea17f496e8eac881b002c3ba917f05fa1dd41e287912482252c2068ead018e03a42138f16a503016c3ba8083159a0ae4776802d041608641808ecf017209d401b92eea4b7164c06b8abf1eaa4be403c800b00b61dd405f925b1e0a0bf405c87d911aa2174940841926314a062c98f5505fa1ddc1e2879108220da4940929125521c12948c77518b61bf41938f16a5030f1417e87910822164c776924106ea0dac756885b02b23c9a92dc0c3157e164c7aa92f900f2016c3ba8acd05723bb410c83011d9e46ce05c8275006e46ca55fc77322362afa8d6c82d23592afe55f8f4f09ea) (q (ReplayFast.packedGroup 6 0x1bdc3724f0381ae016c7208f5d006a4c7a76bc7770e0a3c3c7838f0b0f221bdc24d8d029d832b0c4cd80d70186002c3b987751c6e093c0d1802901da0ae488d8abf89e6002414c805b157e01ec05c87d711ca1f9c75986b31dda386c7324eb380b639c470d8ef6957f13cc061805b157e3b7c72a807d06ea02e4904926e9c6f035c27980c300120a6402d87730eea3a4488d8f2f1d164b0496982b500fa39e46f382bb017200dc26d9233012138b63598e549c370dd40994c4b9d6e47747074ac38012002c3bd87790ee61dd462585090016489c56192dd0dbd2b0e28486ef0e021bcc31d8ac301ae0024005805b0e661c9c9a184b7073a093c73e8e8f05fe386a70fc7790ee61ddc040807f010a379c27689611d1533a617f8ede95870024005877b0ef21dcc3ba8ac3189733a47434bf9810246ec0d180f918952b0e284922701ae142437787010de618ec5fc82fb0536002402d877322362b0c0408e7d1d163a3c27a8e1b85064b42561c77301ae142488d86ef0e021bd4379863b17f20bec03d800b00b64b7406386df01d202e43e988f11102386c7768ac31ea5386e38086f501ae1b2c0048299097243e428d849b1eb217cc7594bf98012002c3bd87790ee61dd45fc92c51cfe33a604091bb034603e42848c4b818e038c07481d68f5f002400587730eea3a1c77f80810f5d2fe606b800b0ee6142437986ef223618ec32686f5268649cc76f8f0b00fa13d417f8ac389363b5a55fc00900161dcc3ba8e8b1e0a1ebe90781a28be33c149608ece8013035c0044515884a30a225bd2672485102627991ac84a70adc15d92448013002427c84f50dbe2afc8bc417b878a0dd45dd40758ee61eba004c25302f61dcc3bb92230e12002400691e508121bf4561829104f601d4772440984a6488c004800d23ca10243bb870900f2016c77080b90016016c3ba87d50fae23cc472886f102612dc77c808305721074760820b06d209d412d44b78ee6446c78b817b00f21acc26284c31582358421982830a263c5478d84a119d10026129877724461c240bd80790016016c3b987750a2a17c400492c51c2638b405c87d711ca1f9c25b86fd1896312470f83c517f217b225bd22300124b14709807900b605ec12987770e12145471680b90faa23cc437881d0fe21f4c47887bb02f21dcc3ba84b68013488c4cd851504a61ddc384817b00f2016c3ba8009053a3b9c71686fd232e09ec041863b248a388c598c2bb25050026911899b00f2016c05c87d711ca1f9c3e988f1105a145412987770e1205ec3b9877500121bf46258d6718920ffc18d827b1c363bc2004cb310106488c4cd807900b602e43e988f10f7614542f891791dee09ec00480670926125c7a68439091215442b0840d1ce1002603c805b01721f54479886f0fe205ec0188009000a001c01984bf03064a0470784d7034a0aec0574b31a446266c03c805b01721f5c47287e70faa23cc437881d0fe21dcc0bd8515223617c40058f030bda386c98092c90ad215442068b308be31454129877724461c240bd92b1258a384c2f88e2d8ee60a7477f86fd223645ea2f8c07900b602e43ec88d5115a1f54479886f103a1fc43e988f10f764b14129877724461c240bd81790ee61dd42838e1f0be212de8bc8f0f25b212dc7168e36a5631dcc0bd922304a61ddc38485152236266c061807900b61dd4958829d1dce3cdc37e827b1ac2491435982bb056a3bfa958c17b2446094c3bb87090a0e030c3ba8f0305720ad410582bb25023bdc6258ef0a50301e402d80b90fae2394409817b04f6462c12d836924cd3c0e03c805b01721f54479886f103a1fc43e988f10f76094c3bb92230e1205ec0bc87730eea387c62591791e1e4b6425b8f031c5b312428984be98971dcc37e87911acd1456129877724461c240bd807900b61dcc7898f1d1896446c1818083159a3c5c05c8ee10fae23943f392b11c5a3c643c892810a2938b600587730bda15a42a892e48a2b01e402d830301721f6c45788d70fb2235445687d511e621bc3e988f10f7605ec3c885d50dca145c28a8e2d097d4ac61298083159a3b8414d830302f601e402d87730eea141c15c8ec11e32082c13a87911c464a066b286cd1acd488e129919d8a1246b28cbc6fd1ab93c0e0bd807900b63c0a8bdcf370d66358271bc17b00f2016c3b9877503123124002801300ce0c3c1534c4b8ee61dd49638f1d188e312c3678c489abb1dcc6b38d610db23572204c99b26524792129c253081213cc27c84f5244e45e24b5c7730eea0f143c88c4a881346442048253001625ac9138e3725ba3ce271bd2c502f6002c96e8e1e97f3154402d856917f2395270fc7730eea3c1c7ad911b078a46747a7496b80f2016c20482531c3e02e4962817b0ee645ec4b58eff053a446c71b517b8812489c129496b8812094c962817b02f2002c3b9877522f603a4063893d12d61e4496c517b8fb2235445685c704a64b140bd87730eea465c3c88c4b0baa0f142f98e9c92c3136c4b042a58b8e0a94539440980161dd420c8408988b4ac40fc4c3f8ee61dd46258c430b9a30fa204c253258a14240bd877308123bfc14e911b0a0e45ea204c253258a1424709807900b602e43ec88d5115a05ec3b987770eea4cdc2f88409078a311c62586cf0db2312462292078caa1c12204c5071e0d) (ReplayFast.packedGroup 6 0x311c49e80891b8e3cdc773829d1cbe039c359813b06de3c840b787e9096a24ae98c8ce88fd3141c55f413b81e6085402f80091b8e1dcc3ba8bc3180605f498c89bb0a0e17b4916855102761fa446a881504c618f403984a91e7502263998727073a01d43b98775078a02247768e651eaa017c10a80f306ea2f245e187910db23d3c13185070bda205c2a88929915e1fac09d40898e661c9c1ce8075078a25040738089128e0dd43688e708f6312dc25ec59310b60dd47784089878a1dcc3ba892912562eec5e184bb0b2638b435984bd01e63bdc7ad8507042a17b42a8840d02761fa43f388d511ca1ec441087f300320a9c0c0803101120aec0d280a71c1d386e0ba8f209c2f1dcc25a4963935e100c4e149618d664b824a3c6d11ded250600487751b7236a49928dda927b24c462387330e4e0a641ce8eff1dbe3954787837525ba24ca49dc4e7094601ca499c7731e0e4c5c3c88c0492631ccc3938299073a00243bc877712660c647438e8b1b5a39f472280e706ea1424063807f1262387a499c2991266142496e87330e4e0e743bc87730eee05ec07380c700fe13b449d8f37263225846fe493b8ee61dd41e2892b127a251c49d885b09720dd477649359ca20dac72d417b8e661c9c1ce80090ee61dd46dc8da91b8e179c0bd49338e661c9c1ce80090ef21dcc3bb8dbd1dfe3c1476f8e5501ce0dd428480c700fe24d4499893189da12e44984299853225044b18c469aaf0a743598ce99e723a9c3bc87730bfa17cc6ab4a298ef217f45144c47a3c20c624b1c96302ae311a628c6b318a1312e77b836b1e65311e14c89411d462afe55f8f371e9e3d541e2894b8f22252a55fc7790bfa2afc79c8bf98da23d6a55fc7730b2628a4753829d0be61acc6ab4a298ee61dd41e2896b188617cc75b496380121dcc3ba8dc71b9e376c1e286b3188e3a8c2f34941853200244a080e912c6031c75181571b5a00243b987750bce28a46e34963928200244b181571b59258e285894100122afc4b181571ba52afe00481571b9d258e4a0829902ae164c00487730eea389c6e3494180121de43bb894106323a2c6d68e7501ce14240638ea300fe387c2fe8e8d09da12e42f9896292830a6403a8add0a121bcc751863b0c9a25047788f4f1d5e3d6402f821509ea25a64b480db1c4525a60048dd30502057479549418ef23a8c2fe80090eea25a42f393190b26039c1e28ead1282031a4b4c7791d4617f40048773157e0f146e38ea701ce17cc4b480c6957f158461f4a7181b63ab226ac0db1d4d134e00480db1b610a66004815f1b7901d603a82fb05f23b9a03acce91dfd002e776836b1e4d00268c8877300ea4c340048075254a3a1c3b987750102002c0d180ed0052134c26a829900fa29c477392c51dfe0ff4359829d157e203a561c50b18a5203e02d880f01712afe279922694e3134c03a8f1300124a9474387730eea020400581a301f238c426a8a710f7623c43f187d305e601f4076805b017204d427984fb0aa217b479c42538dfa146a03ac77322362fe403a92c51d821dcc3ba80810016068c076802909a61354127915900b6094c7328f0500f6203c05c84f3261d203e02d8f0284a72fe403a92c51d821dcc3ba80810016068c07c80ed005600a426984d5049e002414c8e3722b2016c03e880f00120a649628e2d00b61f5c47287e704a61acc876926e84a71f5c47287e70fa623c43dd805b1c8200d40318065026a0a5424985511eba1954246407589a62fe44cd825309aa093c55f8ac300e92afe5fc899b09a6094c040824f09aa1dcc3ba800b034600a40768abf0e661c9c1ce8c4b09ea4a1c15d807d0ee61dd4040800b034603b48dd81a509aa093c02d80b90fa61f5c47888e50f8e1eec3f38eb31c2e386c98e808d1be6018c16991aa9c3701f402d80b90fae239440987d311e220b43e382bb00120a6413d831723161b349338e2304c212e4003820d06ea024472682d31bc5385e02d8e571c363b82625cf1525da312a129c0091d223b047408e8b1cfa01f427e827b01aa020c004829900b61dd405c87d30fae23c447287bb1026385c7228375231e096c366820b04a5385e13d80d500123a2407b8a711c2d3a26041800900b61efc0318e79006200e410c802f08723a2276bc42503e538b67168e709c6f3c5c77c86b31e392afe3ba82b9157d2fe6269919c95873bb49488e648f5f17e42f444d58016034c06a918124490ff699983fd1df1134e00482990ee62b0c269829d09aa1acc98644d58f5e134e561800b0ef21dcc3bb8e371dae4b145fc8ec1010a134c26a8f3f018d3b5e3b9911b1586266c71b800b17f23b5a78ac7730eea020400581a301da093c004829900b601f427e86b31dbe39541ba81330fd223543ec80b901a6032c74e91dd1be9312e3b987750102002c0d180ed049e016c7878f5b1d6601ec97c87e911aa1f6462580b89daf002414c800b00b63a4473e8e8b1d8201f427e92c125a64d0c96e8e791bce3a34106827501961e4471186cd15d9312e06980cb18952fe63bd87790ee61dd45fc4ec180124aca71bc0c31586002c3b987750a0e3b0496291591c6e068c01480f904d2446c76b4f0384ce1f5c1b492149daf18ec96291590012035c279829900b6195423f8ed700f602e43e987db11e222bc3dd88d71e061acc5198f530f22))))) (q (q (q (ReplayFast.packedGroup 6 0xa7435987b10e661c9c1ce847d24ae077c944899b252a017c0048dc700f2031405e80c10ef21cbc3bb84d501721f54479881d05520aec40b80470156479c27386650872128c24548179e6e1dec3bc87771bfa13b40e984db035227ba23ece5f0012371c3b981ed2632300c1b7847c8f63076c0f4892a854b0a647738f370012371c04480bd01821de438f872f0eee1dd44968f3b054a0a6c96092d305724cc4764863309da007c26d827700e62a9c251861b1e690a9614c8f3709ea022406286f30c7624b479d8ee7252a017c0048dc700f201d415281df09aa388c1408e1a854b01d414c82a501120314379863b125a3cec7738f370012371c0f687b11bfa1fa60fd8047017a03043bc877714651ec627a929500be00246e3807901a2388c140847d82de3c82152c2991e6e13d404480c50dde1bd44968f3b1dce01e43bd87790eee04c40ed81e923b63a9c26a9319054a0a6c96092d326623b2427681d309b606a413b8988854b3b9c02f80091b8e02f41528493092a459479a42998112030400487330e4e1dd423e899b0532373c77687b1073a39941ba87e91e0a0ae45f585f18be23d4a3f4ceed00be3d5403c8775078a08545e48bc30f221b7436c8f4f04c6077c40b88af14e24a9a3d8c47d05323d540048dcf01121dec3bc81db03d2050c7568f4f0f221ec41e28f0525a6380c0e9815d0352002c49e47b18012373c3ba8bc902ba002a14cc775011203043d882b9005a0ad415d92d325821c9c23e8079018a1cbc14c8beb0cca129c24547b181121ec439987270fd20e7423e899b1262077c05e872f0e4e1ddc3ba89b3008e479c3828665081a0f14628872f0e4e19943bb87050ef21dd477b8e711eba0dd45e08abf178a139c33984a317651ec639987270fd20e7423e808901821dd43d8829b25824b4c15a82b9057601e4397872705322fac33289468f6324cc1e287b1139124ce7878edf1caa0dd449949c98ee61dd45e18bbb05571acc155496b80121dec3bc8ddb0bce374c6d8896b1b7a4b4c0e989699d8a36823f4c08903d2076c23e80bd01821ddc3ba87e9028625a415c8beb0e0a0c9a4b4cbff17f224a62c98a288fd31de42fe80090ee6376c2f38dd31b6212f63c885f31ab111f603c8089018a1ccc393892d0de61bbc31d86f508fa3bb47a9805f05fe12f41ce8e6501e60dd42f8821523d2098a2f8c5f104ee4c8452c47db86ea03cc17f805f0ee61dd41e2821517762f2413185d11252205a25ec0c503b607a47568a711e9e1b7c05c87d311e222045f18493092a3d0c21c8561091111f6044892d00121dec3bc87330e4e1ddc23e839d0fb64b0496984ed096e12f40ef81d30fd225a47288db906da05d4772496986ea39247368de31c9a27240d4827707f626123f4c4b7157e05f449e44bd8b260314379863b125a01e476987e91c0e12f497d8ef11eb209dc02e82ff01a2463a3edc7330e4e11f41ce808900f202f406080090ef21ddc03a896903be26cc20683c50fb639446dc8e9900ba03cc02384f501b602e43ea88f30fe206040d28a33927602a23edc1df00121f6c1ba836b1b5205d472d47db842a017c06286f30c761de43b987770eea2afc5e18bbb04c6139c25d881700a622bc3ed80b909a6128c878440d83be02f400487731b7a3a7476f8e55008e13d406d840d0aa2178c2c4807293671dec3bc87770eea13b40e989b3078a2afc4e483751d3230646f949c98eea392460c8de293673a7476f8df51caa136c0d48375136525a6399872708fa0e74044800903da12dc0b885e688fb022449680bd01821dec3bc871f0e661cbc39387770eea076c0f4896925824b4c15c863303a6007c23e815d00e60e540a984a3096e267c2c989c91eb23b4c30d8f4688fb01e40048db91b42374c6d884d31b6a017c17f84fb09b611f24b4c08903d21de40ed85fd00f201d45198bff078a30fc778821500be07a40ed80c50de618ec49692fb1d5e25a47ac4bff8ef217f43b987751d3a4c5c78385f317fe35642038c42987f164c0a28c3e99d31dd47038eaf183306a426d89c4982b1de42fe80090ee61dd42f38dd31b6230062f98c42957f1dcc3ba8bc3177612e45da4a33828602224ddc16903a126be13b8e2292830f149914931801236f41e2894088fb00f491b408980121de43bb87750112020c96982b9003e24c423e8e871d1636b473e8e911bce039c06392dd17d62afc74684ed1d1e136c3c8863d1a3911f649887750112020c15c801f00121ddc23e8dc7053a039c06392dd17d62afc98c87051e761bdc6ae447d80f224c43ba808901060ae400f82b505764b4c960829b0e661c9c3bb92dd135e039c23e80c7073a2afc5f58705128e3d4c7768f5514661bdc31e87911b25251e3bb87050ef213b43f489bb128e12f41ba8d5d0dee3bca4a3c94718321b643668c1e93773bdc1ba89ba97d7039c00f91e6957f039c23f807293771dcc98882ab09b62f9a4d7c0090532373a23ec08901061dd415c8029003e1ccc39380e702ba031c1ca814f08fa01ca14cc0091bb613f46dc805f0531251e3b98c01182a12e45f5493d8eea27044d783ff136124c6044850926861bba3f4c7770ef213b43b9877510b6378c26d8c3b1a1a101c5f34299801236e46da8da105fe00f426d80d102774b3c048408980ea2b7400487730e661c9c14c839d1262) (q (ReplayFast.packedGroup 6 0x141c2f487b1100e23543ec80b900ba3a8c7284515884a01e428a892b80be020c3ba82b50576486a28ac42500f214523d8c5ef03f1145602f80830eea0ad415d82d3230a09c476d41f7811205ec0fb87b101be011c39787270a2a479c33247b180121dcc6ed8db10bce374c2128791194907de3bd877903a624ac0fb877b0ef2074c4958eb71d5e164c8ba893d02d2267a0fbc4250f6207dc70381a90f1a27923d8c7731eb6383c2c981a913ad14563bc87770e1217f428a8eb71d5e164c8cb45158eee1c2421285150ee61ec47ad492b8012376c6d889691ba51f6e00487731b7e07dc96d8f188df7020c3bd87770eea473415a41f78e661c9c4994185811205ec14c8185081207dc03f80df0a0e031a28ac6fd23dd07de044817b0ef60a643bc87770eea0bac0e981f7154602240bd877b05321de40e981f7042a017c8ef80790a2a23cc3ea89308a2b0f1403c881d0da20a9c15f8e0e83ef477c76f8e9d1bea017c21281a903ee10363cb89e4881300243ba8ddb1b7a36c435983c526090616044817b0df6145415291df030a24a477842999df21b4478e417b81121dec3bb877502f6020c15a82b904320bbc14c80e108fa1ddc3bd808902f6020c3ba82b505720864177829901c2082c8ef87330e4e03140ed86f30dde0e7431d840d1766077c0ed80091b72179c6e9926b1b52017c933825d01e60dd4975429982f61dd404182b904320ad415d808923be01e414c8eed1e2e3b3c756805f04e2109406c840923150a66044877702f6020c3ba82b90432082c00f8299017a031437986ef081a2e1c0048db91b624944935805f084a485a206c01f00121ddc5c38dbe85331ddc3bd80830eea0ad415c821905de0aec8ef80790012102414c850b018e037c2068dbe8533477c03c8299081a037c23ec509018d10360048db91b624944935805f084a462a14cc7790ee61dd474f8f190b2617f42f98c9d18860ffc6ac417b81121ccc3938299018a1bcc31d817b1dda3c1420681db03be0e7473287db1e9d1036782821500be3c5c0048dcf018a1bbc37980bd1d5a109406c8a29242e2f2413e8f5282f70a6406286ef0de602f404487330e4e1ddc20681db03be0e7423e892b176605ea495c1df03b618ec05e91df001236f477c8edf1e0e39545e4805f0b2603cc1ba8f0b24ce4bac13e826088fb02244f7892b02f5103614c80c50dde1bcc05e80890e661c9c3bb8bbb03d20e7423e840d078a2ecc00487751b7236fc6d88da9084a0dd45d84bc9808e2c12206c1e923be103223ec7330e4e0a6405e80c50de61bbc5dd81e908f92a8e74c8aa31be52eee0448777054a14545d9c047170f1c34582c69d00e51bee04487e88533022400487330e4e1dd414c8dcf1e2e3c141e286fb02de0e54793800b1607107c5d846fb9e0a0f1478b87731d5a109437d8a338ee61dd46148c371e9e17442e58c270aea30aa514cf051e2e1dec3bb877523c527be7838593127a002492441f780f21dcc77c8df51d3a06a4067842503ee277c4eb880709762e1a4e4c7d90171251e39987271e3224ce2c9893d096e1ebe0ae839c8a2b1dec3bc87770eea0bac0e98515078a1ebc49985931d5e2a8c70349338ee61dd46148b05084a0afc6f547af8ee61dd474f8df71e3206a42c989c68a2b1dcc77c8df51d3a3c1c0d484250b26275a152c0090ee61dd46de8dbf1b62179c1e28514853302243b98299054a24cc3d789471de124ce1528edf078a022477087730eea3a642128c290b261bec77842a581120a643b982a512661ebe28587ae936713d492e493380be477c4958933078a08544a384f501ca01e478c80dd01721f5447987f1103a0a9c15d922f122a069471d898981e20602499c9471e0d24ae3bd87790eee0bac276892b078a24cc70389478b2605bc49ec7330e4e0e5425b49338ee61dd426d8b0318760afc2c98f1892571dcc39987270eea37d4783859309b630ec686840702de0e545f342a581120a648ef8773054a1bec0c2c0df00be01e43f483c5042a24c43ea88f30fe2207415382bb245e24ac0d28185030203cc42d493189ea02e406e91fc9257037c8de47e98ef217f43b98ef91d3a3c1c21287b18b2617cc64e42a58ef602243bc87730e661c9c3bb84ed03a60a9428585ed0aba11f61ce89b2854b1dec3bb82eb0ef21dcc3ba85fd054a0f146748593138e30ec6218c29160a022c0f88dea854b1de42fe8ef91bea3a7478384db084a17cc63a4299a3be01e40048db91b7a36fc02f80dd09ea0f1410a80b90faa1f6447988d50fe2207442e82a705760afc15e8da11b6a01fc0288299122a03846d280a701e206940c04299878a00243b98db1182a109428585ed12720dd42ae8da8811300243ba808901820a647438e8b1b5a39f403e805f05fe0a946238e9125824b4c15a84fd1cf2379c15d803d09b604ec06681711ce90a9673e82ff00be3a2c03e80c501820c143ba86f325be18ec27a82a525824b4c15c8e791bce082c3d842a59d1613d406286f30c760c1496f807d1cfa00246d682a501a2036c6f387e91ce90a9673f821505fe017c0048dad25a202e414087d71d0a2394409815d04c60dd4722429981120304004877500f20a646e38ee700be4a54152899b053a4a2423e8eff26624b0415c8ec917d63cec31e87b184ee0344711447d81120a647738f37054a) (ReplayFast.packedGroup 6 0x24ca0bdc09501124b1456e87330e4e05ec7098185085e44e415d815702de0e5c133820b256a207c47287e7096a2454732930b097b017495b44b59e6639c402e836d256d10be0048dcf0da2376a213c59310b60db4795440983b6031a18cc64f23950616044809500124b140b88dbc812b061479b8089258a3bfc04a8319053a1acc7538f130012371c3bd87790ee61ddc3ba87090dfa331462b8d61085605f479089bb14310c6675387790ee6314c28585fd1e72164c2f982ab9ab21e6464e4185812a022496280090eee1dd40c28dcf1e2e3ab47828a29084a0f1402380df186e30c45198ac31eaa1b3c36c8c33185e2c1438342a5842e092a0c2c089012a0614962817b06320f1415282ab08121dcc05e80bf0969102696282ab00e61dcc2c485790bc50c663bb87091df23c3c74e84250dfa1e3466642ab8fd224a41e28f191d5e109415542a58ef21dcc3bb87750092011c916804d133e13bc4e389cb097227120c2d2c5001236fc1528ac30811025604a8f3701124b1477f817b053a1acc0048dc701ce3a9c3bb8423102e47b43824095812a0c640c280091b9e039c044817b1eaa4b147828e1315ba1ddc2118a710e0a13e405c8427085d061602e81851cc910be07387d511e6207497a92b4884f4b1478280091b9e082c10782691d9e012c5824319811205ec18c877708461c145f592aa8847039c1934319a58a00246ed86d11b790ad606d80d11bd5025604492c5012a3cdc77f8f390b2605646ab409581124b1404a8f4f1e0a0f140ac894b1ea9025604492c515ba05ec4b580e7064e4b143bb80950e0a012c10b8b0504d1025615a8eaf01b613d43bc85fd22b21dd404a82b51eb63c1c1e286b3041e250c43982ac856b1de42fe87730b2624a478784bd1d3905ee04481598a12489a04ac7730eea3afc7698e95078a164c60040898112025474581591d0239f402f807d1d0e477c4d980091b5a1f5c472881302de39f474387330e4e0e547429279083e0dac497929882b3025474580891d0e477c7408e75084a05640bd8e911d023a1c39987270eee1c2437e87b1073a06160f48ea282f73a1c73e84f500fa061406c805f01721f6446a885d0fa623c441684250eea4c5441a82bb02f6468473f417b84fa3a3c0048dad06321dd415082bf081630cc6f3825701be2f246174159811202547438e7d23be3a0473a80d91d1601f402f8e8d249a02e43e988f1100210947468e7501b2482a04ac089001201e40ac8dc71e6e3b9c789805f05e602544d9817b0fae3c8447287e702ae397c079836f026505ee004816f1b8d02560ac80891e6e01e404a92891e263a9c06c8ee700be0bcc14e87770eea1c2437e817b01060ad415c82bb0432254c922417b81b2017c17980b90faa23cc40e8eff042a1acc154881915c9025604a817a83ef012c03940958a163c4c75380d91dce0bcc02f80091b8e01e43bb89310fa623c43e38e17017a1bcc377870d17922c146fe8031009606a426d80950df6498a0c2c50b0dea1bba0bdcea71e263ce42c987790ee617f42f9842f1939056603c80890012477c0bd818502b2373c7768f171eaa017c27c80dd01721f5c47287e702ae05bc732800b256d05660bd80890eee061438487330e4e07dc2118159072a109c37e87b18eea0a666198ccd080e2f720acc1850012498403c808923be05ec0c287770e1207dc27e8299084625040b780090e661c9c3ba86fd02b20e746d48375178a0ffc60f44238e661c9c77087db072a3c441b584230f610a9e55f83ff17e10a66044817b030a07dc399872705320a9c1ca89150fe23b7a48ac775078a25823f8c92b1df90a9e3bb8709127a07de8ef80790eea3c7477b805f09ea037405c87d50fae23cc47287f1103a204c153808303ee312c799841f04f24614598825a854f00246ed80e500f23c3c96c8215054e0aec15f8e0f245e24540d289891c8125060b7808300121dd46dc80dd00be02e437e92010fa60aec47882b7105a0864935831a927b05bc499c0090eea36f41e286b3253924ae20f836b0f611f6e004816f1b7d07de004816f1bb506160bd808923be01e439987270eea061406081f71dda3c5c7aa8ead00be109406c87db1e9e07a41ce8e6525360dd45d88be1078a1b743678f05222e20d20fbc185018202240bd87330e4e1dd40fb81e9073a24ac15a86fb05a624cc74c8e9f1d6e392474a837504e24c843d8493385761ccc393839d096e477c03c8933084a036494d84bb127a2504728805d23fd250694d805f106a462c367827117c20dd4726493d9dee3b6c02f893984e2462a499c7330e4e0e747708f1d25ce10a43d8492b8e661c9c1ce91df0eea14544958e991d3a3adc7248375128124ae25b8079084a036494d84bb1c5a017405c87d911aa217449586b312663b7a495cef71e1e0dd449c45158eea38dc96392e083ef022400481f7128e36fa155c7730eea30a41558c30830b02240bd91df00f206147768f171eaa3ab4212892b0a291f6e7568f5500f21dcc3ba92f90f2202e46528c370fa605f4478880103e5145678b8ead084a3d543bb87751e0a0f146188c370d9e1c246194185811205ec8ef8079030a1f6c0fb86fb0a2a3a6475b805f2426020c3ba82b505760b4c06e86fd1d2a09c4922493386ea1ec63c68be08a2b477c03c8773084a036428a8ef709f2))) (q (ReplayFast.packedGroup 6 0x3cdc793841f036e3bb205cc08902f21ccc393824f033e0e5c1e5813301724b140c28efe817304cc773819f02663c840058f1304f202240bc92a506de1dcc05c81d923ba1ccc393824f072e0f2c1fe8a610972296a0d1c77515fa2bec1ff8afe82670224127819f017207643998727072e04cc3b98775010212d40d14133811205e43998727049e067c1cb83cb017207648ee87790eee0a9c27682b481730224005819f01721ccc393824f072e05e404087730eea4a947538f211e26017421581b71dce4b1425a8eff22be06840f281a50266470a0dbc36f04f2296205cc0890016067c05c81b70be205e43998727049e0e5c1e5877b01021de43b987770eea0ca496284b522be068405e8267042e0b9c05584d4896b00a413341b7811217c43bc8777036e02f449d43fd8ef21ddc27641b7811217c4040877b0ef21dcc3bb87752376068c07c81d701be24ea05cc7330e4e093c1cb80810012371c6df8da91b860bd420f836d0172296456682791b71067e00580890012067c0b78dcf1b8e01f40ec91bb036e06948ee824f001236fc6d4926d1b42369417a805d00760ff404687c911e61f544d943fd80120aec15f92871b79067e004878d001212d4005819f258a0ff40448175017104ce27d9326817301f412780091b7e49446d48db100ba109425d8da501de1e3c0f28dd309f602e43e987d711e2239440087e703f204cc09a83690b9212da3c7c009049e36a402e807d0ee646ec0d281f3100a201c47288d50fce1f6409a80b90aa213cc27d85ed1ba512ee0048dbd1b7e1dec3bb8a3101f23684175915f057e079458d878f1ba5067e004878d0012067c25ac1751b9d067e044824f0e661c9c1ce800b02ea12dc0bc83cb097601f48ef824f085e020400487730eea36e46df92511b5236c41ba842501721f4c3eb88f111ca20043f380171b4a03e493481a0802f03bc099400b8016022404087730eea005c0ec81a30052099c13486551969005e00592c50112093c0bc87330e4e005c79b8eff0f620e5c1e581858d66056414e401780164b14044824f02f21dec39987270eee005c1cb819f079645c413382ed030a007c0719204830b002c96280091b9e36f40ac86b31bb5005e0ba801680eb00ac23b4017801602240048dcf02b2376c00492c51b7a1acc27e82fb049e36a402e807d09a602e43ea88f3103a21bc0cf82bb0552005c10784c11b6a136c5c18da08017022404087730eea002c0ec81a3005201d40bdc775057101d6044800b03b203a48ee8179049e1ccc393839d079600243bc877700ea05ec9528dc71e6e3b9c6fe8eff0d6605bc14e8f2106de0c9c276870109b63cec1408a5a82f71dcc3ba808103b2068c07680e923ba05e41e5824f02f60a9c25a842f0ef21ddc27681851e0a3d547328e0300f604cc27c80d1241912d6040847c856b12d425b42a7856a24d20bdc16f096e00243bc87771b72373c6d48375097213b4153400b8112002c79b80091b8e02043bd87790ee61dd40bd92d3057200a40d084d582d6075a0bdc07d02f24a94773824f085e1ccc393839d079601d477f86b3053a135427a80b90fae23943f388130f623c841b7817a8f6300243c6c1751b8d1bee28f85158f4607e2194c515096d055e07788468017022412787330e4e0e740ab800b01ce02043ba832905720c9c3bb8beb0e090ca6044824f0e661c9c1ce81570016266c0bc83cb0f1a1bec3bb870506511bee07391e70be3012437d432981ce093c3bd877706520bb451885f08f1b055c0738777009643c419384a90e091bee040877b0ef21dcc3ba90f2830b12dc71684b9030a0a9a2f8c42f008e1b442f88eed1e0a29c47aa8ecf1ea6085403d84f90c7a26ba2f8c42f00fa38b427a86fb0d6639048f580ef0be11bee76f8e9d1e1e3afc785837501b618f413b918e8da3039c8f345f1885e01f471684f501721f5c47287e7026606161ba8edf0d663bda005c089049e1ccc393839d02ae05e41e580810ef61de43b987770eea061414d92d3057213b4014915f034224b40eb8169096e002c28ac4b90a2a0ad4153400b9dda002c2f841858112093c3998727073a055c073877b0eee061418f82ed008e481225ac4b9054d0ad61b683751dc90a9e1538bcc830b022412787330e4e0e740ab80e700ea061403d81790796012c8788493096a0c9c5c186f50e020ad47768ead1e4e3d4c00584210502296215ac2b5096e10bc25d84b9084d14567288e491cb610841b58bcc896b05d40ab442f80ba017c728442781721f4c47891f0830b093c7828edf1d3a395403e805f06ea13d406d80b90fae23943f3881302f704cc02f80ed0026457c13180c525c5055e0bc83cb049e020400487730eea36e46e78db11b52017c17f807d06ea02546ed84fd0d6636f494392c125a60ae415d8db51b4200a4066803d0276457c25c81e5180a1e446e9409580fa017c004877509a613d405c87d711ca204c8e482630416085415c8dbc81130224962809502b2311a04ac157012a00240b88dc682af06141e2817b012a022496287330e4e1dd4217816f02ae0e5c21385150da2245425a8e648da31dd47998e71083e0db45d844278e661c9c3ba8397096e09b4327924b10b6109c78b84b59e4e4c2c58144278eea164c2138f192472295a217c17b01124b140ac80091b7e373c3bb8ddb0e12) (q (ReplayFast.packedGroup 6 0x1fc2566c5c10f112b0e22284430e752afe1f9835e954716ec2734a71a30609720dbc375036e469c12d4a6187fa11c252dc8a50b29295e2e481f4946b10841e54a33841a1efc8c1825a94630cd41af432986520b12514c5070921286627c90c90c9a2806250848a93df13dc43649d78066125c26f806513974ae404749c788f647124d4c41908360fbc4d448d985f2085403d805f24564a9c938882311b1271617e922a937716440c449b3878a06024d7c41b13530cf488a499f87ea1b04176499b83d6440216fc2df0f11262607b814e92d70164238496983ea023c088d24710050106020834b022125861fe847492a70dbc25e494b8db614624a3d25503e9250e19783c892831bd4355493d89be023a49dc02d049924de09a91a704c524d605e841a926710e42384931843a092a497c73d0f1124ae179863d0df2446412e492990da471248ad125048d23de21c849091b3096c46c82ac91eb0f040c048f38b7e1e22478d21f00cd23ae28488c38872122a40fc7ab10710ba6461881e85cb0ba43c282e4905f0bc441782a891cb10e4471c4a108e9238602880e105c207160e280a691bb155446dc87b0e3523661b483c10829231e04688c70f95235e90f806a887f10e423a41c7838a071c3c443fd887e10f439d42e385c60ff246ac063119f466425e48c989f2146a463d21f00c5230e93887f09183480c25e439b8fe2205488884bc87270e4c396839a909713fc425413b80ee04ea45dc05f1c4522e602f918e9167049487548b180f64ad2457c0d7260d22b627b8be291530bd498a44c580fa131244fc0772579179e03b917e801300242f3406780b6019a031c05b00c501a602d806880cb016c032418180f2060212dc05f04b5024603b8090855301ec154418380f2060a0c4c0790311023603b808c898301f4260425f80be097a131c05f04c5097602f825c84c3017c130413580ba04d209bc05d026d04e602e8138897f01f425f44c380fa130a047c077011d0ab603d82ac830f01e40c3489591d62382445c8eb11711f8647287e090db23c475d47a791e21e9a431c8f110d9215643188549087218c421482b90c620aa3ffc8630ffd21f645988a890f722cc44f487591662252437c8b310f91ff645987fc90d7236c467486991b6230a432c8db10f5218646d886a90bf236c45d47ab91ee1eaa42ec8f71191216e47b88c09093218446c484790c222c241ac861111520a64308868903b22bc46b4819915e231a40bc8d51159204e46a8848900f2354403401991e60062406c8f310c91fd6479880c8e37238c38d47ab91ba1c6a00cc7ab00311e9e3d380188797034c02d83ca8fe3017c8be47ef87d645023f4c08322551f9e2fc911c8563020c15844cf810a133a057c07f015d02ae03f80aa8c671cfc31943638e860d8a1b2c74306c9134604284d08573020c15c42b381060aca3f1c08321bd0ade04182b687c71dd41f145a98ee616a22d5c7730b5516b63b985ac8b4f1dcc2d340a980fe02a2053c07f014d02b603f80ac8c631cfc31846398e7e18e231ac73f0c6918de39f86368a9f1d042a743618e860d821b3c74306cd0d7e3a1835e8ee31cf43b843e98eea0fa21f2c77507c90f863ba83e08a630204298419d810206720cdc0810335068604081a08b5f1dcc2d74089896602223edc74322151f6622091068faf012c87847d58012376a3e9c0091b9d1f260048dca8f6300246e1478f801236fa3c6c0091b791c7e0048db88daf00246da45f1801236a226ac0091b4112ee0048dac896f00246e3442f8012375a1fec2e10f110f2e95f806286b701e407881a703010ca641f81cf91b620a20e6c1cf0f0e073215ac6c705cd0a9e17a80d9084a0c52127c6c709cd06de02f8375256d068e03c8189055a067e95187f482f74874099c8af10bd02260058def00161dd40448416812b218443a40898eea002c393873301120e64049c1e7083102261b4800b236201f43bd87790eea10640f580890126025496092d32346074c15d819f06b605a44cf89a8812b0da404987750016106405e80c1232a46c43bd87790e661cbc3bb8731012a04cc0238b8300e605a411481d1021200bc054845909cd04ce3ba800b083202f418f91b10ef61de43bb81d305da0d6c0b49293133e1e7c4ef409586d2024c0058775083207ac00487730bce04ca049c08900161dd420c81eb018246c48ca842f00fa0fe43bd8779012a4b0496991a302f6074c15d801f033e0ff40b48a35133e1f8c3f388f111ca1f1c3f980931cea475449b4093857601f40d18de709b6024a0d1c07d01e6060c97884b901270334049419f801236b46d885e71b6a3684079803d035203340468183030b1f1c05cc8f10fdd02563ba800b083246c40608175001236e46de82f90d6602546ed408980161dd420c81eb018a46c48ca842f0ee639447228e4911ea39a442d84fb01720224099c6d7193d02e600591950eea10640f58e4510b646c4724877b0ef21dcc96981d31bc606a44eb87991401022603e8e551c5a0be4379863b01b64634131400b80121dec38f87330e4e1ddc3ba808902f2093c005819f072e0f2c05c8dcf1e6e3c5c7938e652616107c5d88133258a3c1415081a305d60b9c518804701be085c1b0826b00e6296412682930d323d4a099c7330e4e0224127819f072e002c05c8e651e2e) (ReplayFast.packedGroup 6 0x1efa904c6090c6543863a190e0a4030bfc92d51ff88f648427b8c37505fe38da7b5c6c7014a13c27b4c3ef08313d8e118928a9ec33d847b58f5f03523da27b0cf611ec606ac7b84f61835a069c7b051e387de478a8fec4d708ed47c635e8630a3df00e40328457101a1ef28f6c525229947ae3628788a3d321d489451e7901a11528f2c75d0ee1388e1fa8e22a3c716dc0ca81d0a3c30fac3c450e187e643828efc2cb063d47762db8788a3b709ec13a90729bb71b141208ddb06bd236e3aa88db229930563c08c14a3ab007c133441f883e09e418d51cda33204e28e5c2f31175472615c82b3238b0cf48e1c3ed07c5464606881ab0b2624f40c29190a38316dc0eb51bd841a0c0412e48f191e22212438c86710e146ee284848aa35b02fc37951ab89c6469e21d84cea33b03a48cbc5f90411465621091c0a32303c40d581828fef454c13347cf878a0afc3fb8181000a004c3e747f78fee47dc41187cd1162001c046518f87de43828c6c5930311462e18193028f9f0bc43e7518580ba4a9a8c0c4490e7545fe05d843b00ae00ba8bec5a3223d45ee17c8262a2f3040c2b2814ea2eb037c03951598a0a1124268514190d6229a89bc85d107144ce25986b48c2f20e442187ab11de185c3b5512b84d20094063511d866205f489b51198a56445e3b1873aa21711442a38893112e217c42186230e2e0d42883c4511e23180c30e47118e221c4c78850f38b7a17f2718c3b71c6143ae22786830c39437e0ee8e0aa1931e143c181d303a2013c0554f558c123d52437c86f1179379e319863100b2379a846c6cf1bef180c6fb86b4a0d30cec08e8364a07f217435a500587ea1b1c05282ea9ff7116c233802e80eb007403a4ff9845e0c341644fd7a112424c35990989f9b180c30f8de39bc622fa7e0c03302753e3e3ac869f0ee13d7603f80830d8a09041764a7194e2019a7add0a31fde0afc8574f5986da41a27aac6990c613d4e11786249e9f1d643b84f4d845e3f5a799c5bb1e653d1e2298f438e363cfe43a85409e7721d438d4f398d7a1e2279bc5c309d93cd68018ff903523ea2781cf0310813cce35f8f1c9e5f187c795c85f107d3c9e196834e8dcb1b9440e92a69e433ffc0d48fa09e3b021403f84ec9e3708bc78cc6030c3d25d63ce879312e93c5e30182a10d6d3c5689985429e2712e435d4f118a860d3c787c843112d3c2e322873a9e0f25643cc897e982b30541764f0590d6214277cc85f0c39387e1178e1e9def3be477b900503563f3277ccef9207d3c0e43a85429dff021404085330b593bf601980652572179a4aec79f0f2625724b8c9590f4a25c277ccffb035a3f0277bc1a703523eaa779c21f04d13bc698d8ab1a3324842550c05301552a4e5588aa1089e2a4a776c225044e1cea773c07b05e24a9a500c43914013b860798e6c9dbf134462c85b51c053b6e03e84fb10d93b4e14a8ea7212d3b3e13a820d04693b2609283669d8b078c1ee819a9d8303a475fc1dd018d3aee0748eb783be031a759c509091d3abe1658ead84320ada753cea71f1e09fc8464ea7852609e41488f8899f71a0c33e8cfa9d471e6c3c98d029d3f3a5474ece9d0f2a1e646654e9d9b3a1e8c6674e999a821e646464e958f361e4c3cf8ccc9d2314cc6d04e8f8c06188a746ce0b018e020488a4e8b89b613647d6482f8d6620ba744c03309b6023a743c593097d1f3e15f808d0f9e2ea2740d1f70f9a023a73fc6db0a3539f606b84f51cd939e607780f31f3939d6082915c9ce300643de4e6d80ba4cba734c2bf042a2ea2732c059005d397e3078e5b8ec21cea72bc0bf0ddd395604e82ea9ca318dc36186c5015d393605f8269003e01ca724c6fd063539160f080ff029d39062ad8e3b8a0e123a6fec5011bf938de90681389c630cd41f983609c5b0f7415b4e2781c602aa711c5c3014a075a5cdcb9b1c46294c3408b9c9c471a2c33e8a4a97372eac52886851735387e300861e9c3714942a14e1782420d82707c5b90f11381e3ae86a10ee1380e29985a89bfb11042454df78c3a37d644588cc9be71dcc3c444798d7a1c32237c46f004211e26f5c05309c6379e21d84709bc7210c1a64ddb8e6e18da6ebc6a10c61374e453886509c1373e19b91149b9709041b24dc78d4618c26e1c763072d36fe44885409b7b1cd4319863100b210f42384db9866a0d8a6dac85d104936c623486369b5b1d8c0a383969b531b3c35c4da58b6e36860ca85a89ac318340174d5d8c1a182c0174d578a5a169a102c3ed0f1107f610281fd018d34763fe81b3821e06ca3fcd2590ff1343619783ce99d301f403d8cb58c061aea64fc5270b3132761ee928498af01f427e886c84df01fc1374c53803a091a628c7850f0e139a625c5b50b59311e21c92d6822307cc088808c9887014c0544411878a104261fcc3918b210ec87b4c3b807601740668c19002e30a623d87c6983306b40464c158e861cfc1264c038072035414a849900cd30062de81d697ff011c0544bf983c203fc0cd45a18b4214c25f8c08d022207d25f3c105066e066a5f1c0e7095f01342574bc986ea48425e2c5330b6217642d34bbb8aba053a5d9c24907e60924125833906c12e1e068803f09be0242598c19b2372041c2d3482f857a083c4174b05805603ec07e84911607195c32e873a95cb1e143824add84ea)))) (q (q (ReplayFast.packedGroup 6 0x36a44fb8b94941302142648e29260a16d42658773096635d414d817917f23f045048f5709e2112c23a8e37211a45fc6b787951ad945fe30186bb119a234c44588551d1e08c46868a6ea11b35e43c98d769c6f13c47ab8cfb1f8238a45fc89eb25e60b3415c8789044a1c741ce83bf243538463cf8caa9aeb3d5c3b985b50e7a1e2416685b50992132c278847513d628343ca8b9b8f4632c2506cd7d0f3232b2504cb4f171e2e4c30186bb11a621541e7832b06622d1c1ce875d261504de08685b50ee60fb43c4873d14121cfc39e82af07ba06641f6810d127216d426484cb0536021425984d7057613c42259307005e03248bf8059009a118c177831d0dde1ac45cd8d75141a099c1b484890aa2051c7088a03131a08c409b4e11821e38e47178e111c7e13dc1818d3180ba38da506c73f0e421c7439e86651a62043c5018a0b140e28348464d319bba388402f8d309aeb35dc3cd8d7497372e3c5c98b99172a2e6c84641378c061aec466888b1d1e04dc30f521b895a05da4f6d21b0a8d04360868f5713d94c3e64793018f26323297dc79319754a4e3d2879716d13f0610f82b89eaf007c15c4e29817a287e15c8029033527b62da84c90ee627b439f8789059a287a67dc0f9025d287e98089f78e121c3434a86f293db24e42da84f10996262a4f5d2e713d31c2434e86f29317127c23a410d927216d426484cb0ee6021425983ed03320abc3c49307021a00ba09bc451130e27ac34589ec821b00c4064873f0e7a0a6c26b82bb09e2112c02b8059009a118c17780e9063a1bbc3588e2917363d5c04887cb243e480c7e0810d026e262c4fb868b13e904de0d68daf1d260a3c24d8068821b1cf439f86b11c521c8438e810f021a27a450f8603141a1aec33288cd04ce122444583690aa2051c31181370462231c6d34a1f8e7e1cf43468a0e941b33ec9498a1e93d31cfc39e8a0d13d21a0c50d4fc19c7217cc70c4f579c0a17cc6f44e299d6217cc7ab4d319c7238bc7108da309ee034417f8fc0927316d426482d3059e0b5c051809d25f602143b982bb0f121cf4983930b1272282669887931a6524e639e8a09260a0ae40638029043e07640978e211c32387471c8e2f1c52017c17f80db09ee109449c4a09821e2824986c79314154c2e5cb879317314c1e0cb80c6a5f70b3c97d93018dde4c02982c1e3018d4c0e2a1839f0e320d3a980c7970f421e943848ccca5f71c3438492f98c9a1bca979c1d904114bc65b392ed8f262da23e7c2f50f9d3b4e0308ed297e303345f852eb83d22eea921c0d9248525a60668968982b1df460a441f85ea107a724c0dd1c91104617d8410836f0bfc0db4b058a122c12495c27d12554a4603f9290a45b00f491651db84fe476a88cc74122313b3e01b8ece99f719ac67d493d81a224f260cc03b18314b9e35f870c93af03444eb48b185f622c2456c0db115922a606c88a8898b13f4262489f8066227a96fc5b725bd4afe11092bea513016494444bf89ea12fa4cec1e513394b960f283d09c2f0fcc70b526381c6498a91cc03b24713dae2e18f6aa5c7079c99652c583d6106a748c5b71d21005e02e80168bcf032c2f3522180f21dcc03e9220a2eb1dcc3ba81a1005646e40628c5903c6002a7aec33725893c1632492689c630fc47ae496f824238c24b6c04722e916860f285a0927f25b449f896f25ae3c1467440ad8d821afc96992e3017e02b405592dd004243a2971c6c10d7e4b4c61c84d125ba008405752d3a5a64b840554da19872134401684471b420ada970c01f05654b7e0ca85aaa5bb1e143c192db832a4b662d4873922294b5e03c807b1a194b4e05f82b3005a13421e5c7a5079525ee283855b188d25564bd879912a94b463ca87a312b54b2611982c6a58f0cf41ca52c587d60f8270fc66f1c3d4b06014801d0499071607081c4a57f0dec13552bd842e09aa95cc73907314ade8cc8064854f0af415346ed8a0a1bb295ac20d04e6096a959c2f724554ac628581eb0bd145ee10a917aa54b015409752a3a18e433435990a2a53b114c747529b8eaa1d2c3a88d948d1319fc34452998ec61d842465297a22a0b2c891468d8d1233dc3458a968d131a343448ad8a52b114c2288a90a52719a433f867d19f9231e01988c6a2b7158c8ad529181be44025ffc0df17fd4a26165862f250b086412552838a5a16a2940c0d109f204ea93cc73b07fa49ce308802e897f10cc26c84bea4df19348dd526d843e0aca463c0cb118d376e0698062934f011424a861b08ad267628185a30bd1265e1f88dda931f0ef43b849819302263c4cb82311339263e116822f134d26064c0898f0466260a935c31f0d820c9a906c5bd07ea4832934c7290e421cbc39a9267a2a609a2931c2cf24c3014c053525d80421222921c1ad2485495e2df854ea4a3149c2a04969807625a28e5c20d23950f462d1819c85630f44158524d848e18da088c1ad019a0442925c591097d492626b8470a4870b0c046523b8b6a13b246dc52511b548e60d680cd011d4646021919092d306b44b452378e6a153a919c369027148be1ba9296a45b0b0c04852278c1218c2912c5d3108e1fb2911c17303ad1ede3db851ca437225c4218354a42f085445d521586aa484e7958624a41f0be491d4a3384ea28ca906c6c10f11472e13891ca811302243e9520b928e) (q (ReplayFast.packedGroup 6 0x1e645cf493f8116138247dc93f0d69059647d92e125a649b40428da107de06540e980c5099a44242d481d522620894395815102ca434a926c5a921b71c8c3c450d38732106a69ec7931a79423642183529baf14140634c8b863e322a47dc02905651126224843b249910b631b86330d4611c209bc051015104361f68775021a04dc21688fb125e16741f291150e6e0d0c19e841b017a03142688021087602a41768dd7049923ee980810d249e04dc47d4e558f3a4c3247dd31d263223ec39f8e55021e404e4698f578f3e423272acf5712ca404c3cc8cb908a639541188a8ca02736342298e5504622bba7abc79f0f2631fc65d84531c6e395694e8d77917a22fc42188751aee0d4a71bc231151d35de38c8544927f1b2c309c6670e09166e3a58c9a885b10b4980873d11f62e4a216c10d026e0fb43ba842d0e7a24bc47d859b0b3a24fc6d4829b0966407474e8cb5119a2244674861314161e644ec461389660a6c74e8cb5119a224441e810f0c261a6c3ac93030ee1184e08784b305363a7465a88cd107a0abc3098d771c222f5479383a3150538463cc8e29181d35de157833d2392104c94646138892184a674c7a50f2e279463f810f08a6151a216c42d0e7e23ec98e49af87462a324aacd77128b1e74708442da49e0a6c086813709664c742d888fb0e4616a40bc931912aa259421688d394421e644f1442d821e10b465c8cb508a62512216c10f0f32363465a8453119a234c41e88910ffe15140d78719085a0d3a4b2cc7d0f3234924aac7930f3e4c6463f89e51976114c0878cb5128b23344488546927f1a8438682cb0c6645643824925875e0ec45444923876229ea48fc6090d2a18ca48ec3b3148123ee2d8820491f314ec0cc85a890ab114c89448518eea0cf472f47f98882140426841378b6e065471b410d87da043404284c90b6a4b640cb8136885306744d742d7994a434c64d41b1867a104c1f0413787da04da0c7c173073104de9a08e55018d043688d87730b6a063c086813725a2255209bd11b0b6a132426587730ff204dc39f8f56826f04343fc82d722360a6c0d883cd026e24fa1e6c7a50f2e256a0d8c07900ee23e4491891d19d2234c3ff885503620f34214891e8ff3446c2da84c9099602141f682af2026066442842d780f201dc49288fb12ca25140d987f925ad04de2da84c9099604dc2d482d721b54cd6212879112b508163ba8204a6671a3c33b8ad4a66317442ca532f91163a3a996c0c508354ca60158c58a64f23344458f10821b043488d5325a6461e643c98ca2a64732943cf8d68a6432e4c2c59301a4ee1e649805277991e1e7c6a04b95975a2e543ca8b98975b1e5c3d08bac9af749dc3d1879f0f4a35ea93bd2770f3a1e6c656527799961e84657524fa49e1e6493b531da63a4c7e3ce879f0f2632c298ed31d0f321e946bf531d999e1e5c6574d77998e1e946bb5319a6324bb63cf92eca6332ebc3cc8b66a62f21ac65a531580420932988c4611ed54c2e0fd80c6a60f21d445e53058a0a0ae40168c58a52723a441d888f069e1c642a152278d2e489a946c73d0eea1cec8e1875d083549fe41e8354a43700bc1a291438a6e1cea64fc527193e439689e8540a11b1e4c4f25017875a0ebc5734d338c961bca645c5050e1104363b985b5021a063e1fa818f0f12322639e8e9e831f063c2da8c88831f02142648c8b014a0fd40c78d3305713a7674e87990f4a35ba74eccbb1b331e5c6534d8b8f321e7c62e4d53a5e24a4c3cc8b989a7f34348a1928a9a6708649a082ee991716d40ca8c89a1ca16a262dcc5b191e1e546454c5b8f321e8c69f4b93969e1e643d28d32969f320c3cb8c8e941b34f43cc8c88821b04348098fc10b6a16a439a872b0e46148c70184c909961dcc2598d99169e42343778a0d0572086431b84610911283614d82bb0f1228343d1879f0f32316c74e8d531b160cbc80b86031b261aec3aa8b92941b28343ca8c33192e32dc19787510c06333644a88cd0d7528366668cbb21ea326c3cd8603065e3a7435d9017119a330c3aa889493d727ac3d187a5141927ae4f587970f2a32b24f5cccd0f4232c216bc2cd05ae27aa8bfcc9b0f2e32425a7cb4f211b16d426484cb0ee63d5e3c482cd05ae3d5a80ed29317321e645ae501988a244a26ccc10d202616d46cc85a8a02f199434f84889b3316d426484cb0ee61c8c3c482d7059a3d5c662ccc50f323662662d27f198936a66d48c1d8f3230726d4cda919553d5e4fb89eb89e227ac7ab8474a02716d471bc5a90e461dcc1024e2987423c9a6d4c797199135f61d28f269a5f11ac1218636821b04dc0864a1fa02e40743c89018826f16d409b8a1e97372e6c3ca87931b2d2e6e9468d9a826f13242658085055e06641f685b5026d2146983809d10a200ba5c9c89511992d3e5a787950f462da25a7cbad0f322d9250fc5fd03b2287a504c029057124e60ec80c6826f4c1c017809d0bfa13c4074813690a711ac2784851863a13c409bc05905dd0436086893902f216d42648773010a12cc09b8e291eae4c1467d8a090e7e1e241668b4f13ee0a6c5c98d751a1a213c4288853107a21ac3fe8d2f1b522e6a697c32f140e34bc6be8cad021e0ffc1a781af0856404a6bacc4d0f3230aa5c9cd790f3232aa5a7cb4f16ba2e4c14d84b317320ffc1e6885110d6) (ReplayFast.packedGroup 6 0x2b6056911a83671414382410d833a10a41f240ad8366283408686c10d7e26640d989d3015a04340d984b309c2180c3c582330ffe022c437844f17264c042c38cdf0f3231823ffc6bf1a121e64638478b8d822cbc3cc8b0c89c31af469c8799190902b608686c10d7e26640d986bd015a12cc5798b7116f626945bf8b790116180c3c98b7d0f2e2ddc2c3846f16d6113c2708ff310ee1e2c81f47fb853632d20d9c10d0d7e1b0425989990ff627cc35f878325761ffc0d9933b1a421e6463d41b38d7e1af43c18d151b0e022c3c98797036636146b5844d0b0e33ca3ffc6c1162d1fee08686c10d7e266443c87fb13421ffc1198453253a26b445e887513ee1e643c9879713c6162c4ec49f793b61afc2c58ce91415276e7ab8a208fff043436086bf13321af43ff8a130f32276a3ffc9a110f21fec08686bd0f0612cc04581b3089a1ffc3cc879325ad1ffe086878310f21fec4d084b3011606cc226810f0d7a33e44fb8d8d0b0e15dc6b78d4d1c36225c3ff8b2c93ef043435e879f1975268608686c10d7e26644d088790ff6043435f86bd13ee28e411989ad08a21e643cb8c1d0f26259260ec6bf18be161c63a4a398f3231da4fbc6bf0d7a346411989a31a4a26b42288cdb0b0e344c3d28c7e935b043c6bb8e8e93471e7c63f47fb821a268c3cb87930f321b043fd8b18934704343608b1b0d821e943cf8b370b162d0a448c231147121e64fb810d0d821afc4cc80ad0966307468e8453135a268c5b4808b09c24c643c9901d10f2161c448934c935b114c35f86bd0d821e6498c901d135a161c045824914aa11bc7a64d1d8d7e4a3260ec6bd21a527de08686c125a126663c1816525b923e62928f028c7f181c36c863e919b18e4319846b1ac1043608693208e370cb41a641af9e560d52086c7f90b6a132408681af0e3626647ab840d0bfa233447c88d293330fbc2da84c9032a4b6c2d487350e72448c1f1863709c6074c0da90de91f71cdc891471b8ff216d40d784c9010a1c6c2fe88cd03fe031a47cc6a1063e1c32466c0e913ed20f619e87698ec20e6238dc0850eea1fe42da88f9035e1cfc26584b3203a4c746d48789021e1a8441e871b0f2e1da4299875b1c061dc41ea839f0e761834304802f195211ac9698639119a08ac93f47698f2e4c74350917f0ed214943a88bd50a860cb444688970f56210c47d471b907a4c7480e810f0af64c74350917f0ed2149470d8be1112e21d4196875710861c6c47dc3530bfe08ac319483da63a40742bd87990f4a043c6a587690a4a3c0c70847fd9e063c9a3b4c3bb1c0d184e2d2873a835f1fe42da810d035e187c3b489db1eae266430989a28ed31fe42da81af0c3e10343cf87990b162882206c769081a27623b4c7990f4a282a309c23313be12cc3018613116a217435a86cb0e0a278c4f2869b25a6277230fc77507de065492646138c063a3c30f844b0cce13c4382870d010e1b2c18286b51b6a0b220dac09b0402074a0d7c1af25c206d4663858b1b5106d660e858b249d06be08687f9268a043c2da84b3035e184c3b481b5107a08cc47d85fd03de1ff42a385430896148c38c84f10b520d4c0438d1c91f7043c25988fb1afa0d4c1968be10f2e2f5247dc10f0b6a35ca0dac7990f4a23ec119910b0bfa07bc0da83a10b163082885c7a50f32180c087931d1c2220fc42f886b1d1e1ad422886cb228a33ba47dc10f15fe2d0c59b8e290b0e210458e887508a2151a3b4c603021e12cc3b4883d046635cc3ae910b107e217c43588fb0c3d35f6301883f10d61ad4365885f1d1e11446be879725a632a49a18c64a2170d541a9839f0e321dc43338543260e187a6bec83f1082217c43a8e8f1c3611448bf857718dd35ce98e85fd03de1ff42a3854308a21494636857119311ff6449889710be1ffc9a78e8e836b043c1aa89ed1082112c3fe84f1010e06d241ec77507822c6449790f50f2e1fee2c58b108ed312cc3cc87a50ed208cc3fd858b0466180c56983ad06aa20fc42f886b1d1e387c35a84511ae61b2c9a18cee8ff71e6498e87fb075a2bba3fdd10b0b1234123b4cb43166e161c51c8b1d075a08c488546138c2632ec3cb8cb90b16329a309c7991d3a162c6c641af821e12cc3cf87931976180c0d78b1b0466184c36586b50ed22332309c603021e1fec41f885f0c26187a3fdcd7d06aa0ec453541af8c061e4c3cf87670b6a132458d8233035e1da641e888b06aa1da430f41af867a180c04284b30ff6233465a86b505361b2c98e85fd0e1207bc76081af02f20fa29a8c69b0ee14d3e0da844b010e13c29a6cb5316ce1144894857b16b14d2e34d934987761dc29a3c683220d4d1698c858b20394d0e34e8704a67f0cb41d0834ca67b0cb41d08233069921be270886f0c454cee229808b036527e636586b493a727e43cc89d2a6731b2c384533780a202ba986c76726014c0e073831e93e728743cc89de934327cc3cc89d0933326843cc89989bc70e946f1929ca5b716dc1f792daa303111c8c052e18ece493a96cc6a10e094b5e74e8cb90b0e319a596c5f5036921fe1188a2c8367043c270887910fe22443ff85450366148c0bc85a896172cb43cc8b0a9a3b05e468e88408893112464584d0889300b40108448991702fc64552d38c0e1b6435a52d195f21e64578528d96ea1e645aa50d396be))) (q (ReplayFast.packedGroup 6 0x1afc30f81508ea71d443a98bfa8aef1dd45a18d551a82149474f86bf21c22ebc1198a0d1a0a11442bb4c5b8d7e43f463d8503187d28362c481508c3f16f41f781950c3e445489685db0bba382a272c77507de05442de936d198a13943ba83ef02a216f49b68c5b0a4e28343ac85871a12325c3cc8c6b267e32fa64bcd03267e364a506cc5b0a4e16440a8877507de16f49b6873d1e0605e42c38d09141a1e6464b8c6b0ba211448728596941b340c2288a0d0d0e2bb2684c7a30f2a31bc228867f1419316e3ba83ef02a216f49b68c5a994302fc2f644e58eea0fbc0a885bd26da1394684841326a23282272c15107de16f43ba892f09ca4db4650cca10f321e8c6b34ca1994a1e54650535187de45140a88195225a031c26485db25bd33662288cd8a67f11443368a0ca3d347a44204d278a4e14a46934d619ac20d32993c4f905fa2722939c60f24e50e963a683a499e733cc0174e8d80b211cc016824a8bbf20d440541b587de06542998e910b6e337c2d685e10bbe00b426881b51d194b4665183ad1589451e935870aa10b1a14547415182a24c7283ac6bf09e136a63338f1896f34abc28c4b3788a64a749839250914f4c9c9b5461781ba1bf417b9244874b0cb41d287ab1e86185c473834d0c361daa44ac6bf10f122463ac9350903f4b4474746c98466224216bd307253905464538e9d0af6451c99f82d70e7a229c1f78775103e17043c486c902a236a49b082ab0bc6407425c8c7b0b02092483a8799166e2de4569889519dd41d66488cb113e617448424d619e563a3a44ac30d0d0e41d43819086903f451c99f82d707de05446d48b9326c20aac29384b9103e0cf43fd481f8c064074155881f0f3232445ea85d11129207e40f8cb08aef15042b6d3071d1d0b5e39e88a707de1dd43cb87a505ae17043c485770d9205446528c7f1b5212e48a3856d0f2e1e9458d8b69046632948bf85e30b9231ec12490848aef0b5c2e083ef0eea358216bc7a50f2e4cfc5c99371228e329463f8b691b522c6c28884530972180c1198c6f0c4615dc16b88b48f731ee445a537182a24cfe1f787750b8635869b689ea82a315ec0a84a5b9392205c2e94895912a296a5ccc4b91ac1207e6ac8b370c06303c6a58b9904660cb42948757103e4cfa44ac32d0eae2252448c89115f14d2e3ac934aa6df1d741dc9350a6db1afc497536b8c061ada9b4c233058e35cc78c41518b6e06541f793690e561ce466f9115003e49b496c816524fe17ac48a80bf077602ac1cc815103a505962db819502ca16aa9b4c5b7032a0fbc6d285ad24fe49329b3c2c71ae720ac45f44e58b6e06541f79145122a07ec6b985ab09ca074a9b2d33f1e563c629b1c5030bc94606282918118b145068a086b48a7b00b429e535d8a8a4c1c7884c9f84661c6a3fdc4b908a6494464f889302f221ac3fd91149e071dd466f911500523c0a968d13b11694b1e56184909e0700b429e8eec9a2b4c1c31248fb88a62832453d31d26ba35ac78183ef0eea36a44f58b931b0e16dc155852726c212e42c688fb02f2435c453886b193e27ac22592d116e2345247dd14713d61a8435e83ef258e23ea9b0cc750f32344a9afc3a115054d766b5931d0f4a1e5c63f85110b1a31ba9adc63100b2091a9acc5251e854d5e05f85eaa6ab140c61c45358a6a1cea4d0c32d045a26829a9c72d0ee14d3e936837d07c1245620d83e291f723ec48a8632945b4d3c588831314594d3e188830f150544c620d9130a69b140c268533b889a44a26e3c6bd1b8d4cc63048634a5bb1af448f52db8d7a18e248ac059122921964328892a5b307440ea80e101554b5e29390d6a5a7007c01684709cb71cfc3048e5aa5a3344c2268cee9477117431b485390a60ea41d58a3c90a728ec1d98b448143170c36180a110a54b1e39b860d19bd29a694689af94d20e844d7528d875e0ec41d28a58a4ff03046b95279875e0ec453e4ad1875e0eb4568524d8a0617aa8c7c08121b9453e80b83e0a28b02040128cdea217038c19150df96d20ecc52a50dd87c60f940419016a1a7020404183e4a07f02fc2f2501786860d140174e7d80fa39f27f9c0bf064529a653483ad17bd3d363d18bd49e731cfc79c4f3f88d210ec2684f038b820fbc39f87750f121af44f54e118d2e3d3a6c3c6bd125d23ee31888fb0c7136163328d7d8a1212226b9c1eb226135ae39f86c310f1358629493309a131d7419e83ef07c249b46844d438eea00bc1a192789a7310ec8744d21809e029a68ec6c10409346680b8cc698f702b42c28c7a9a2b1e649698ca89a130eec963487f846621fa67cca8d0f4a2b42679c7610c221cea676c04f01c6029a674c3b3148906c619e81b101f2445266fc2b322290b5e89d82d698f72cb40564c1d875e0ec45474b7ba1ba1daa224c6bd08912de659b822d15a52dc635e86090d2a18c25b5cc7f01162c6a597c75f0e7506be0d78e8e965b15fc98e4b178a0a1c2a579c76124f128e635e92d894430cf41f44a0d941a3c42509c52508a2441c506cf3f117926b622989ac93ef14946a149f3846608c451149d38b86453a4d2c453193d07060e082ec93430e8c1a649998a4e11442a048798eea463a43bcd050f2e33b2437cd8d0f3232e23ffc05908e91e2e115808705360bb2270cc8b187106c619e911503620672214c3af1509) (q (ReplayFast.packedGroup 6 0x1af49b643c985420f229b6cb7122c2247a8d1c0590c61458602c916108e1062e8d1818b057e1e3249ec03f12794d6e39b821b26b54da619b8360a353078c8ae4c538052314a3d6c1d303ae02048d480f90f5a015c0059361887600ba9a4d0e90c1610ec31b442d803e00b4216533f826a4cf6007886ca61703bc09a530981c6378a975c6b305512296452928aa35300b4014877322ba46a406292dfa656002a0dfc1bf16e24c741018e4121e5328605e8ca091b730743c98b7d174e1e645b38c3511b633025d1cae1075a2e8a587d29b161d4b661ca81610739236e64c832f0c0e236a08dc3f30235493692685aca51b141c24547078e0e2d0a93ccc5d07f63082842c4cb09cd34ae1d983a914d527de69389f71a5506fe0df86bd0e7e1dd41f79084837f1af40df891f0d2a49e435e82db0e1949fe21c91568237439c8ab811a9bdf1d848a8873a978f2f1c6f75279a5861c3208dc11b06c1494601a80649bd72da49458c3699ff29e451fc3af147d071667f8679153d06fe0df82bb25864c740e2857f1bd529de5358a7707f62a3a8edc5250aa945168a2930914b12c5e58b8f8123b6419a917cb851a332aec1d68c98974f34645d3522999d22d64909c3b114fd46ae93c8b570766290a8bbc22d251544661cc81030e7541a68a883948e0f366c1508c5c837f1c1c96181be9ac74bac0bb4aa18ec6450a0dfc6bd037e1c322aec6330e6e0d7a0dfc70700a601fc35e873f0c4e18bc0e28deb0876138c55080bd017e41a499591ab037e44644d741bf8a5a2a8405e80e1017e17048bb83bf04da06fc2d4857f0ab906fe2e081be8abb10644b685eb0aba358a8bbcaa1017a02fc029807f2233454488c857f0a5a17042f585a9037f06fc3c4515786720cec017506987e6117c8345151867e454279fcdf30f11071635e81c50e11378e8d68708838b1c1c02986bd0e7e46b405585c3263a37cc3c481c50bfa142c3794d638b2e2c5c8bb4b978f322c6258bcd631bc51c1e5cb862f05b61c1c6f58b171e7d45461a0802ea28b100c2038a6c8e0f1cfc35e83f5172e18bc16d931d18e61c1c6f9d15700152e5e05283f50d7a1cfc5cb8deb087617046f990e899d30ebc6745069825641a26f7cc35080e2f7a049c09307292e5e1fa86bd0e7e2e5c2e081230f12002c8d88def03a12e5e1fa86bd172e0b9c02980a512da1cfc238802d04d202248424b97965a2e5a834d06906ca0ce40174b9780a60294238802d05712b465688b969ac70a1c1388f86983b358c60e8aef075a333a898cf99215e09ec84b512d8a5217448a650eb951e330c33d8c6ea1cb1e5c54150df83ae07540fd915ca10b1e247a3c5bd26392df65be8c8c9e071d8c8a84b7f987a4a2c5bf4ea7814a3cda74cc12106cd3a4639c839497730ffc2018bb89bc7422c8ed8f8a979f30942038bce96fb2acc1d68b7c978f100c1ff8bc69b533a9c14b829305023e126d2c0fb01fa1cea3a9c7470ea53686100930a992f325c84582831f15358e86f8bae9a9f1d749a44caf8d424c72568cad1195e0ec45414b97972e29241d98b5c9a3f14ec2d44d0395d60eb46654cd98e92354264bc27d052a3e1a4d7c853135d2d360f589a8935f26bc5a68b67074e294a639c5bd0f11214e9468852898f43f461f84c7220931ae3af86649837484c1a64bd38c0643aa5cdc1950b592d1616188c6966f1bf43db481f903e435a587c74f1a9d28365ef879918411fee1198231146d187e21c848c8b2f3e04812906720e641e4917904e8aef1a0c342867d153505960b2857f02a10e963b38b9a836b23a43b54165836a1d9c9278165067a0cdc392832b036a180c30f879f1d2a225463585770b2e149c1d28afd179a08cc59b4597961e2f4c63982331bc515de5ad8b4516aa149c3a68f4682cb06d43b3924f036a1e7c0da81650f262c6a0b2c577036a187c506816502a21d9c2de83ef0f264c9498c87fb04661afc2b6844b08a2139c6378c7b192e165c9144a0d8f3e1d0c44a83ef141a1fee3b38793264a1fec63f4a0d82a236843c98c9b18fe149484288fa8c3f4c340da416587de065430f8164874b180c1d245779d2a06d60da8577141a340a59ec45319b128363928895067a0cdc6358e99263228349928d09046615b42298964941b2cf468f8d631836331c2298a0c9a0715dc74f4c6b867a1ce40a885bd07de06546d285ad0bba02148984b1d8f322c72506d33d114b3c3c92844e59a061e6463541b589ca229492784e5036a22946d481511b420fbc50693250ff61e6463e4da989ca22949804da18bb23a426c9d2af0a3906d627288a5249e06d4684cb190f322d0a0dac1b526023a7c35f877521c24c9498c8233192e15b42288cc59a0a32fe3cc8c6c8adb15b49284c978ae2054262dc49b1b6522962b9815089cb13942bb88a4941b35a43fd8d24914b0fbc98088a5264a493c3fd8964914b0fbc0ca8165a22a229448a83ef02a216f40ca8cdf003e4b6488a926d005a05942ed84d102aa05b42d6872b073122960a885bd018a17746d092de8aef162c0a844e589ca15da2cbc3ef031a49fa2bbd24f07de45140a885bd0eea15dc74f86bf112a438430f8c5b010e026c9928d2726321e6458c8c99046617445068179031a06e42cb85fd114a440c4458da8941b08cc8a2912307c64454768829b03d6440c33393688c3f) (ReplayFast.packedGroup 6 0x2bce8a88af2962b2c5465e82a1185d4ebe02d80d505e227229d6c7830f0a074a89ac5b10b7a0672438c433098221c422b4b73808e2dca81ec4dd05822c9a3dcd2df0876002a30ec5270c06114c30e84b90f713fde8948525226919d67fb8675035640f29d5c7010dd941063618638a00f03e407e85a8a00317042a74ffd8f021dfc0e84ff7835a19d27dec1ad034e3ef27e7c2ff04c13a463958e9097b3330c617840717b13f0e06580669f7f3efc0d581a71f9d3efe7e181ad208136066c08fa29b133ff40d490069b033fdc0d490008ceb3f2c0d38fbe8ce319c433a8ad915d619a4570468b95b2294c1198a368cfb08b41178b9c8ce31a2c33e8ad70ce22b5233ec66b0cfa2b7a345c6790d0a1a2c6c04675a756362433a8d82a75719bc3408d90a7531a1c6c4539b806e4e6a9d3c29500d54e9601b80649067201c41953a381e604d29d0c0f303054e7e10f864f04d14e7677682b6a37f0bd48df539b850e018a25dd17509754e6617f886ca72f00cc032539583ca066a8c4c2f7231239229c9c4f90586185a622cc452421408e812836b204520a641487d0a723012c126824716bb1b1431849b7874e0e8c5ae498d936e263412b8a04a71f182434b8632a71b087c133538b8a02110424853899e0a45bc31b46e789fe1b9a9c3c7850e194e160878f26a70713d428d538184ca091a9bfd157005e04641b0537d87d60d928f2c3b923c94dee28184ce86531d0c19450df80b2437a9bcd0dd01fe00ba129c0dd04a505fe02d817ea6ef454c135536d8caa28029b4c247226e0ada9acc03501e2069c0698183123e019295fc4d9134d4a4695f8491258e00b41c2826aa50703c40c14c29a47230a400b527f8b664a0a47cc8f91e4d49e606a806683e7034c0f9925500c911962328dc6a4870cbc3d54e719ce2019a916d21f00c9488e61c86bf187d482e3308268a33b0934125918f87e20cd41db8360a2ef00ec9214e4985ee392274cc3f31d312e6e2db8b9a9a5f1b1c6974db18d8636c28b0c1eb2521450e067922c9833033460c41fd8b6207f268fc5b71a3d2d563628b54a26f0fac9b4484b8606212a7b8c05f1ee143ae0ee919c943313d450c44eb81a6482a274c4eb0f0613a2870c49700720192770c0791dc1427647781509ea7224c42f8f528c1f183c2444f3f916e189277fc3f10f11380e02b84709bd71bcc3824d43818a1bba66cc07f010a13ba645cdfd09cd2f168a88aa0972f04fc1cc4b8b87de020404180c11352463a5b9c0df01552da60b881d68f9f033c3e74b5b8c7218cc3058470968746c4005491fa3b21ef23d6c65f0e7506fe8d78176825706fc3d6812b0d7a17048a1412b923e1eb42e0812b07ea06fc35e873f16864c725aac60d047618ca587c1d922b9236e93c8cce8f5b2c3c2e181bf0d7a13c409581bf161e236c54085c307ea1af439f858f04061eb463948db8b86236a587c12b07ea06fc35e873f1e8e247c5878b43840631cc60081d315d21dcc08b91a9018a30e40054b0f8b1e2a062ba931c923f3d1c46dc12b0d7a1cfc10245358ec614d219dd29b19b1053615c82ec82572cb40df812b073e236c0a68a811e8e2c3c0a88b7108ba1af448f805906752c3e09588db029a1af448f8b7100b211c4013839f24fe385a0a6c6bd123e2dc402c86090d2a0e7c39f89af26da314c9ad82470ec2099422e802507320e546c2814d0aca350c20c411b848a046a46dc12b073e236c98e8a8187e61af439f8c730e66385a51fca81076628fa540cb53076229e246dc12b1e8e1af439f931d11de080c2fe85750b8e236a491c793183922965b983ad15551d264918b5489c34b445c5444996b60ec45404329866a397a162c2a1058907f62ec8e0282573d1c0df86bd263a04ac5b8891f089608ac1948f3308d243f464581fd187e37ac2fe85a3039a042c98c89ed26010ca609586950e7e1af498e88ef06520fcc639877309c2002c8db870c86531af4095891f16e24c742bf916082571cfc35e931d11de06fc09590f721fa1174645932b21c22294194412b8e7e1af498e8f4702560fcc639877309c22da2095c73f0d7a4c74477812b065311246678b4315de2ebc62e8707061a08b4194917688931e7c875874882574c740df8449161e0fcc095820318012c3e98e873f0d7a23bc452c793172e493c98c8799198230d454686070db20a848bb91370d6d112684e88a5263a1af439f877318e60fcc2248bc511de1e4c587924f26324c043cc8cc1186a3264303832f26b1062e3c7818b09a9229684e86bd263a138439f88ef1e8e1e4c45283f316d31af439f88ef1e7e3bfc38448ef8eea0fbc639474999862da43a4884311de1daa8a1c46909e142763c98799191a31b42268c7c914b4c643cc8b19191a30d484e88a519453bfe8db800b0f1126763af91428677163c911833b1dfe455a19dd22306760fcc4ce53618102020c88a509d96ce08b4546442d8d7a10b27efd09d20da0b0c7ef50c5a17243043c890c4a4470fcc09092231c2d437e042936084030fcc090820103ad267609090de8bd317a44ce937583d60f8a9b9c77326e52bee20183ff15f54dce8a89116a6e302ec18f4deb87e61af439f87890ee64cac61c845d09e119de347867715c52da65b48a8f163608b46f54d1f8326347a88bc533222d31ae635848895d31e2457481d2a6db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c7718275041a06da09ec02909d61c94391813d0212078c38e87430e7a011403081d902ee0efc1ce8eef84d21b04668d20b240d13ae02287430e7e4b04014873d19a204fc0ad816101fe26bc1338ea11d063b0c7158ee3034e17d42754cd18e861cfc960804500464d0406b802b003a1b0437a8cd11b9213cc39f874108ea3b2c24b90e10f8a20d428d84d90a023b32668c7250e460424076873f008a008c9a080d7005600743a086c11b9a11d46688eeb8a121c12668c73f0e7a1c04356941719a21eec3df90e10caa3ba2668c73d0e7e1ab431d877f10c63cf42808507090e19542738eeb1dde3ba426c84bf092e33442e88cdaa83b1cfc39e874319ee2a741188b6e9e7b475c23d827517922ccc8de920f06d23cf464e8f0ca82f18ec7378e6121c219543dd8e4f23ae09d48de4dcd8d82372628484a50e09368636d8064831f15e42484045863a0074902801d00561cfc3a0804508ea12ac3a0873f008a01d426b801d005611d4a0e8da1063a506c09f8da706d203b401186c10dea1c149d88dd109ee48443f688350a3603446cf80a502ce505a022cda1283604fc6d383690e861cfc9608db301da00a436082bb1b9201140c78dd50e0a186c90887e5248e1fd45c38d9f059e36ec107823704ee482c6db418fa83604fc014871d0e4a373434e8269031d3736a0d873f0e7a1ab409f871d0e4a3732a0ecda1283604fc39f871d0e4a1cf424989830d5a373632a818e9b43506c09f8da706d21d0c39f92c11b6603b439e8da10926260c3568701242218ec6ec87eb233619546db8301041a098a6d0cdaf01b6506c1b4831d01da1bd46d080f7022e369c90887ed106a50746e68dd0a8371cf43a183bf2835373608b8dcd01ee036c011871d0e4a1cf43a1851b09e6031c0f5816d072e506e4d78dc09b9b00ac00e873f0e82135c23b80a91b92137c6cf4da19b5e036c3a1873f258236cc18e801d0056008c3a086c10dea507ca0d87011bb213e4a1088830a36135c23b8dc909b2137c6e68d9f0a06368405454219bb2368c01580230e4a1c8c15d923d248e30646cf82cf1b760bf410782a90d6637342819105018e168c09e8108a83f368c6d7877f0bfa374445685f3110a480c39e874315a20074a0f92051b81507e3a1873d077e0da409f801702ea369aa0ec4f70056007439f8741115a146c26b80a908ee37a426f8ea8a837008c3928723220607a40f28108a82f1c94391941703b607640845419a55e146a755c4db035a3aaaa0bc58904114f46360870527921d0439f846f0efe1c943c08743063a1b0400f801b00b2028c17684ed0a0a4f4406354159de645bc176541389fe47eaa08c15f0731503e39e8743077e26bc7964c15805a008460a498389260c7436087051306125424b8dd502ea01cc7968021170a15446be49838926260c4b6940d1e92126c6e4540d80a64f224c1c6c10e0a124c3bf873f0e4a1e043a08743063a260c237913109da0bb421d85051c1611d400f93d185724dd463d498389261dfc3c087431e9237fc24d8dc927a201cc0ba81711d9601247918ea9051a075c719834b035a260a898c77f0e7e1d04237805909da10ec23a506b89e237fc3fc85e709b63d027c4cf8920fa425c13a8f989f133e2414182771f013e26833828f1f0d36a66d4906b052e3df26d4c28b051a3e221f3c3e703c60f8264bcda9192e44c29add35b04912ef61ff8403177943963cc90e4932b1e5c4ca540ba80a50263d28797151d501e082819aa80b2a0c3cc8ad2a8072fd461e83fb191d31066208bfd07f6326aa00ca3d13e62a129ffd3ff18de1e9467753ff8f321e5c63253fd81ce45929fdcde708dd25c64ae89708a5714ac5975343876e36e22aac5cd0aa9336636185bf08d233624cfc07f0106267a8a0c01b004a09322cac4b92282165281cc6bf268525c681c89710186009c2c6857b0911438e17d87b2a073030c0138f070ae6161c2444ff58d8e438a790cf211fe93ffe7e3903903563ffa9fcc6c31e394d8619e9360a7ef020c040833d07cd3f260d58fc8a7eb02ec19353f38182106a9f8cfa10c363eb29f7c5eb0b6216b29f6d26b0e094fae2a68474a7d3020c04083ed07c9373e041808107d6373a466c6c311994f9e3c3878508c21a8c2788639247e4b9a9f2cdfd09d90d1e016802b068d4f8e3618630a7c31b0449752378b7e11a491b8db0a72b00ac29c8c4b272a169a9efc3ed27be0abc8a753df805e066486e53dd8992176c2d353db85da4f6607180a8a7af1e0c38253d5873e1cf43a189af028e15e44b681769ae70b246b98622a427085c9054a4188a6290268cc79319352e1639e8b8f170a33a668c83af24252e1639e8743170a33a45ac4b8f8e7a2a02599c20d04ea097a57ac79315692b265248b8f045e2bd249dc059127611d243fc87f166608b456453d38462264a9e8c7430e7e012c126821904921e043be896d0fae0baa9e7c7810efa12a4368896d05d54f362718476a797035c87053c98e7e1d0421f4da19b42031c0f28ffca78f1cf498e4c0d981a1e945ef53c58f3235529e1d3b10e09462606e918887730ee470353c1a12e40c41ba90ba959b1d041fa8acca77f08c41d1832d1f994ef62ad87d8a777111c2cf8c58a773369401753b7809e02ba9dac33906bd4ece3628632978b2f1401753b18a163aea9bac1e526e9) (q (ReplayFast.packedGroup 6 0x1dfc3a087430e460aec37a8df905160844225938309e2380408a8ddd025e008405641158e7e1d0c8cf834b0026292c52081148423069439e87410e8637fc97f8ddd233e0d2c5c280130426084408a8a530a4a1d2c7a143b581ae028c04f803700ca1f0440987bd248e011439e874305763bf444f8b8709ae136c0d28df1182a26bc14583691c1a14341a583b50f3e294a706c743008a1dfc3a08723025e008402b80ad1e8137c605182bb113e035c04f803700ca1ef49238b871dfa01146f8816d0a1b028c15d889f034a035c77e84db09ae027c01b80650f7a491c5c380450efe1d043a187231c66143471a4df1834a135c3bf87410e861c8c0d681731d5614347544c15834a1dfc3a087430e463c8c792850d887602b2213c3dd083104f68eb87bb0f7d028e39e873f0926260c3568701013e0aec06b80a3027a1cf439f86ad006e1efc031828b0caa1cf43a18ee3077e05b40b0817306d238847278c3b1d2d04f624b84930e7e1d0415d87bb0f7a22ac92385e709ae144428684db08de3d0488f87d9277a16442a885d31e89028e31d8e0d0caa37c413a87bf230646f204fc73f0e7a1b0404f80a3027a124c4c184970e023ba4356413d81ae027c05182cb182a1cfc3a19141027a1bd42138e1d1cee37fc87087c5106a146c27984f71d76381273bc6c10146109c39f874100b239dc47287049cef027c051873f0e86016412682171be21b043bf87410596305423b84ed01ae450409e831d0e02141470484091d820a0c6f092011bf5387639f874109ae3874725c05908ed387626b8dff09b21fe47004de58a0a1342213c09f01460b2c60a8743008a1dfc3a087230d820aec21384f10302136c26f8f41113e0694056442781ae1cfc3a080591bc906060658efc815b13449a690e9018a02b40cd85a88147027c6f680a301960aec77e84df1d96127c051809f1bda032c39f874105761bd49e8846f0e02135c76c85e709f25062051c09f1bda032c03b805b0e7e1cf43a082bb0926260c35687011db2125c27c8ecb08de195426b8eb90bce0c04967409f85b6027c249849720d5027e06b82db059e3af403d813d0e7e1d0418e86c10dea028c0d2809f0372070c0528e771c3a060438088e51d9a3b2a0c0c03501e201fc02d87050a124ec403284091d823b443dd8e4b1d8e13dc23d80b910da060420292108147035c16d82cf1d7a01ec03f813d00b601143a087430dea3d2c70e8035084e007c05180531d963b349d8920b1da23ae403284f705f247ca766cebd1db21fe427c8ecd08661482213c0d705b60b3c75e807b00b60c7437a80a909ae3cf476a87011db213e417e84269e7b035c16d807f027a011436086f50cce3cf438284f727623b427a5c04f025d3cf63a0874309ae029428d812f110a387490f92509d27014c39f87411e79148626c93830d66220c2eb84c0827b04f406980cb1d262e0c6f4413d8e7e1cf4360813d0a42124c4c187010d5a3d2c16d906ba81a3b2a7a5c49300b61cfc3a082bb1dd23b2c76c846f09ae19544728eb9060237b401892809dd3124c3bf82bb059644c42788f011e960bf483586550ff21f1c7748f41103608549754de5a3fa3bf2290c13d008a1d043a182bb0a424f346f28ea91bfe227c0d281ad254a38ca6f2c2cb182a1dfc39f87410d820aec02c847709ae13b46f28efd1bd1379639f874300b2093410b87410596305423b84d7008a0aec37a941d254a3bf46ee803500ca1f1441a88ad282e38146f291050b224d62a0ec73f0e82305423b84d70efe1e0415d81a503a6227c6f89417110a487c035828311ca3822a0bc6f5115a146c70284f303ca33fa9e6c7410e863a4c7658ded113e06940d68e1d25ff015c0974f3d88764f32290c13d05b63b2c0298e93008a1cfc3a087430dea148403280351c3a04bc052843908ed14863e28835115a25ec768413d85761bd422580391e7a04f416d849700ca487c3e288850a424e0c766452185b601943dd80b9059e3af402287410e861bd441a88ad1da24bfc88f84d71ed6028c290851b025e4b942f784f91c3a39dc76c835b25620f1476352ff8b22168c73b87410e8601949ac87bb1c3a02e4027812f034a060c07981551c9504f615d8f3d0072112c022877f0f021d043a186c10dea13c409e8ded092e0b2c60a80650f8a20d44568e0525fe142c9c18e01099e16442d18de503a64d649528ddca70713649c152ff9c1a13e49a6851b09b2380209ec2bb092e00e409e522d8f7a491c5c34f3d80723a4c5c184971bd204f609e8b869ddf1e4466d4dcd86020a0c8c34cff8e7e1e043a1831d0d824d047058a5780fe4504176413da45a1f2a022c13d02da00a438e8725027a03dc3a1873d008a26bc77783989317162498e41b78e860a2c67f941c808b011406b813d01ee3964022873f036e008c9a084f301da00ac00e873d0e821bd46e684751e46438424b87bb0f8a11ec41a92ff0a3e15442f7858e836f031409e80f71cb203e474187430e7e4b047618045004600a43bf8723036e07ac76085a91d42034c4c58f2321c2295c3dd820d08f63b8c87684bc931700ac00e873f0e82262a52bc045004600a409e80f70e861cfc9608ec301f23a0c0db8ec11d42034c03c803700b603b487087bb0f4e10cc88d8f2489d744448fb8807026a295c0c141b79cb21c7439283971e3e) (ReplayFast.packedGroup 6 0x83c08a88b109e613dc6d58cff03ca3742022c041033e04446d3941b008e011438e87250f020c74360816d072e0844a0a8269036e00b4279818f091508461328cd0836f036c3a0874300fe0b3c7a581bb1b7606946d5807b01e612f43d9920305fa20146ec81f5133617cc6e8419f808e0c743609205003e33441344111808e010415d815f283605840aa838d1b82368c6e28421033e36cc5c181691b3e00c4088419f8e7a1d0c1a5892316cd02b628480ac82d31cfc3a18217049902b69058661005a1242023c041008e36dc38e87250e7a1d0c0ba8ee3282226ba023c1ef00821dfc3608047015a506c0a1814719fe05a428385fc82d31cf43a08dc90b1d02b60af8046813f1e5c60e4047808e010415d809f015a369c6cf8c3b02da368a056c04702ea027e020871d0e4a1cf43a182bb073226bca0d8df91cb230ec0b58e2a808f07bc020871d0e4a027c02383990147028ca0d40478e4a1c8416d82cf04521c7439e87430d820efc1ce87050d82010416d80ad059e01142848cff03c6011c6d38dbb1baa36ac13b839a808f01fc3bf804712da05a4251802f1ffa11042738bfe815b36cc051c4a712d9027e05180410e3a1c941cc809f2835028e05182cf0e02084c020819f02da02b20cfc047279d02b66d38dbb1b4601ec06d84f901de1eca051c7010082376404fc4b112d90106022873d0e86027c05182cf00820efc1b480ad06fa0dfc0cf80d304221c040db8a3304270be41808f0c836f034c02d8edd036e3bd403d9111264d08460cf80d300821d0c39e83bf015a0dfc1be836901460b3c04f8037008a0aec4c193a50f761ef423d91d70fea06dc5198b33060209d431d820d0fe208dc7298f090272186c78685511e02142447b41b78e821d0c7278017097a388473d81bb1e95067e02087430e7a0efc056837d033e0da405182cf013e3a6c74b82f901ae28ca056c19f0e861cf402083bf06d2027c01b816102da02b470c8e4701de484488887c1036e260c758828f00d106de0cf80410e861cf40b080ad1c8e05b470c80ef1d4a08441df83690e02035c75a80f589f20452056c21100f601040b080a3013e00dc02d80d3015a397417d80f50e0239bc27c922b243e01948708493281a398207ac211008205840568e5d05f6034c04f820f00f6028c01b82bb130639ac9d2828f0f761ef40bf881b0fea13cc458823719fe390c30d81e51cc2399c74984fb1cc502b6069809f0422083c03d87430e7a01041df816d06d20e7c0518037057606dc71780ad05f6385410989831c7a4e9414787bb0f7a47ec40d847b0fea13cc5d49211027208d411b8cff078603d4950861903ca20e471c85530f55084e03d805b0e0238fc27c92cb245648f490f82a921c21acc7198e931c6906de069809f0e4a1c743a1873d00820efc0b0839d06d200dc39f81b7002d0846392871d0e861cf402083bf02c20e740b6819f06d2028c167809f006e1cfc7298e251d36005c06981b7a2221f04032849313061954356419f82e6010208ac07b21c502b61078369097a1f943f5923d233622c4717837d15ba3882020c04501460104167831d022a056c3a1873d135e1d0403f877f0e3a1c943c08723072e0774063819f21d608248d7810d0b4e4f7426680ac833f07740dc89a8822b1d0c3a080450146010408a82cf013e0aec77d820f1c5606dc0d281b903f63a0c07889a91e3e22c40cf89b2836f028c02082cf1df601fc04f831d0dea083c03d805b0576035c0db820925e6077c0ee8e831e523c7c27b82fb10e622c20dbc05b0bde17e479484f704221eec44081b709ae1472108c07b10da0bec17e8f1f1e621424760411583863d2a020c0a3013e01143a08743008217bc10881151d4238ac0698f4b034a02940fa9255036d0456020877f01460b3c022871d0e4a1cf43a08743135e17f408a8f4b02aa06ec5a68396822b1dfc02085fd0e861cf44d7806102ee050c08a421180c2042c0bb80410efe17f40f481158a0e33fa020c0411d42034c04f80a3059e3bec02d8115051e3cb43808f3109f208443dd93a521c2124ca068f2284230bf403d886c836f1cfc3a093a521c2124c2378f22822b010475080d3013e028c1678efb041e00dc022831d0576018c3de87c10f8a1fd44038835046e06dc08a81a5079607d20dbc6f509ae06dc7918e931e4a13d428d8493281906de37a861b1e5a1c047988497119104563bf87410e861c8c37a8c4301523c8c0108497015a4e0c792404181460184022873d0e821d0c36089af00823d2c0bb93d50286163c6e48cfe80831d0c39e89af06d22b4404f828b01460b3c01b8061057606940208177037604547398e4701ae235208ac28b006e0f2a020c28b006e1cf43a08155028e163c24980690f761ef48eb87df0fea0454712919f0026010208ac369051600dc10787f1233e388470c838d146a38ba051c09f006e08ac3c0831d0d820bb405180d700ca1eec23d83b5022a08446fc81b70516035c01b80650f8a20d43de87df042637a40b3815b1bba378407780408427035c04186f5115a28d47028dfb03d6382c88184f30a0612ac28d8e0109b237fa108c73d0e86084208ac3b501ae028c04f803700ca1eec23d873d0e860454108c3bf06d205b46ee801702c2378208ac1a5076a035c051809f006e01943e288350f7a1fd43ef86c1008a))) (q (ReplayFast.packedGroup 6 0xa3c14385b99f6624b47d3454f8b72153a425c84b1f4d05661b480bd04ce4e3413682171f4a3e8403d82fd12262bfc0ac8f5e92270da41368fab06da3ea40ba8015073719547d941ed802a3ecc0f68369255107b600a8fb31ebe034c7d580c51bbe37740588fa1050e0a2c7d38fa9125a3ed4181865504d23bcc9488fa50aa20e6c03d8fb109fe34c20bdc0790f6502c600a92ad1f6500567af80b11f6a005414792131f4100560588fb5002a0da4330826c802b02c47da8f5f01a603140bd8fa1006e018c3dd87bd08f6203409c92110aa200543308c4727163eb495f8fae82f702c49098fb481633d7c0698fab016207b47ce81e51f621e444898fa70df20a540bd88a906d220c48b8921f27363e82489cf5f01a607b47ce81e51f6213fc05880c100b6377c6ee8913051e0a5c7d08fa9042e45c48b78369070a0dec32d873b020e2efc7d6931b1de24cf43dd49139f6213fc489836922e23e84706d1fb1c0b4e3403d8fa492273eac7d8879109fe034c90e881d109618ec8b7891323f63e820bdc0d3084a0a540bd840e9c030b2c19141ed83de04c40bc81ed00f202c40628f5f1bbe3774700802d042e0e6c7d08491051e198c8fd915309fa4eec7d74e0181623d7c27c880f81e601e440740b19ebe02c417e830305ee3e947d58fa7043e079c0f18f9b1f3a37ec7d08037051e43b446a4dfba2e2104c7574df986020a0c409c5011f5e126c06b88129be3035c0bf4aff83ba07ac7cf94131f61056610f82170c22007c039865509463ecc31a93f102b20c7c57f4de98cc215440168de18a1212426ecc2fd1f6a0bc47d3866118a937460f3814e9b9b05cc7cf406f81ce09a49028fb3009601349988175009a3eb402593f11f423ea4146806f092a2a5a6e4c3f12295102607484089b8b13d421984c09b77205493891112456003c9084db78dfe4e0a6d7c4930932122c21c8fac9b5710940fc4da780ba0dd449b922b24ca49c40098262926f003c00889369b473e6c1c68faa9b3f083c17c827504b931560738f5f01d23e7c0648c551f46367c66882689b3f03240738f5f01d23e7c62a8fa304d203240738f5f005a016c05f848b0922124c2a893a50f76487c23d8bd702723eac67fc369126933466ef8ddd09ea13dc7d78fb107364e2a62ac07b05f209d451991fb24020da427b8fab258a3ec2616c47b21aa0da41c681391f3530ae18281ef00e203aa539c4f714e530569f785ec97e322144409203267d2fae25486551c9a122a5ecc0e7018d1bb628a88ac881701e405a80031f3a102c0f983c10c2706940cd459d81d23e7c06480bf017a3eb474590e1092e1eec3e28863106a12fc28c85910bde17cc2f28fb087230e347d583831f520e2c1c88261027e050c1b48ddf1bba021428280c70192056c7cf86ed1f4a087c2ce91812392196430946ed884201ec17d89c9232a4bf40d292f708163e741e0819a8b3b087c376918123920acc2ce82b897af01ec17d922a84c32f5c7af80b3016e13cc0a3836902c23ea427a84f91f5e3ed4623938b1f5a18ec33090e11f461eec13f91d704c12f5e0ae814709ea13e47d78fb5010a11049c587d917ae1d84330806f20d12f5e279808509ee13e47d88fb508821224038899a97830a2c13a8fa907063e8a5dfc3fd1cc92ea66ef8ddd2736018c7d08031042e00e401783fd1f592e161c68fa2969b02fc3784b0785e20bcc17b8fa51f464e7c7da4b01900205d47d48ae5885607e20acc21f042e0b945f580e7084649ac0ac8ae505d92bfe7d28fa11f4e0b9415e8afe95fb37746ef801f005a088c1108afc95ff0a245174afd894e08442448afb817e01ca56ec0dd0dfe147a538c1711ebd16762ce8d1c948347540394a3589261f624d9c503277526a625e8f9c930710cc7d6892b8946459247bc07b242d23c61b488db9f4a32747ce48c982ea3ea245dc5a3223521ce37c863d04fa21cc03d807900223e947ce892b07ba0aec8d0487385e6017c45d91cb248a082c10a8fa105763e941588e2d056e0f6466f481b8c7a3734001801114e1204e03e84f5230d19d60358f5e8c97496c7cd4619a71a3e922b3c15d1f51158e3258f0a8aa71284937450d87ea02640eb44cd8d7e4322216c6751e690f9e5ec8c5507f6305a1e5cc1319760fec62743c387862f5c2038c2c8787100c1ff8bbe876b2f6420183ff178108462af8210873b0e7457e8b01080e2c6a1cecafb15fe0fec583439b8ac6159c8a942a9978e236a11acbd5080e30aa109cecb09be37b2108c5590e7506f60de8788836f0fb41f3419f991a278c0878b66831f45446e141158a521652088c5c309cd028e26f84d91f5d011e06b88f1270501160168223085a11da020c041008a011c6d78173008e01046e080451b5e506c39f871d0e4a1cf4360815b07320e5c0ee8cff170a154410880ad1b921ab43824047808a1cf43a18047077e26bc051404782ea011a051c1711d41011e38e87250f020c7436084a712da01cc00f815f0732482c9039414808b01040228369283605ac3a1873d008a0da44d783bf1c560aec0238df90082506c051815f1cb1028e60c87cb240606b401d873d0e824c2c5f885510bde129c2c74047808a0da402080a2808b07bc02082bb008e04440cf941b1b4e036c02281771b460df461d80ef002e37146cf87e5059e0b6c91e8dbb1b66) (q (ReplayFast.packedGroup 6 0x194249849b1f663c1432a82110919206e02e81450006001401b92111f42480c8b786611f6a205e27c83032455203e13d92788fdb10948df46ed8a1216e600a897117b10a9e17980d9041a097440888152336203440b82a71f6213dc8c285f300fa3ebc3ec911b0aa216442e942a78a12156c72093bd12f612243268faf1f5a10c495f8fb2851b0bf49754277802a031a12cc1e104b23ecc12fc0210da23e9c2208faf00fa13d458381711f3e0364720864d0caa3ed47d181750dfa017c7d4886d085609e492f425983c2110421c8fad004213a4051849502ea3ea48788fa705262a420f0c5070ab612220ecc01505ee02d65ec8fa6816309dc13e8fa10fae3e9a00ac0151f4605140588493016a3ec40f481eb03ca3e6c7d58f9d1cf20bfc1ba80790f6613d47d784410fb2178488240b5816a3d7c0b88f9f0be613dc0a280151f46017c0ec8f9b03ce07847d58f9d05fe01e44e4880703f210842b341d989ee02d47af80b10926051400a8fa3018a07640f18fab05fe0dd412c863b091e37f42a88faf00fa34c20ecc0b51ebe232400a8fa30162124c05a8f5f03b20bcc7d387d71f4208347ce81711f3e17cc27b80c506de254c13987eb0fda466c423825f0c76123c6fe85511f5e164c2e941d99f3a01e473c84f7016a3d7c0a280151f46212c3d940b58162124c0a280151f46031424b849b1f5a3ecc5008c4712f618ec32685510ac23ec47da8f9b10360c046d38ee11f56078c7ce40b1828a00547d180b109f213dc27a8fb51f623ebc0f481eb03ca11047cd8fab1f3a0dd405a8f5f054e12f414191111f661f042a98149a1c23eb205ac0b109ea3ebc27b8fb1094e4ef2058c145016205247cf81d91ebe02d47d581e71f3607ac7d885f303c639e47ce80151f46129c0ba8fa906de254c62287eb0856466c7d387d71f420834139825e816b051405881d91ebe02d40a48f9f002a3e8c02f82ff1392201c12c8f9b03d23ec42f98a730dea07e405e8425064e3e9a12cc0151f46017c0a280b505fe48ac938837504c6004c3d940b5828a00547d180c500fa01e405a8faf1f3a11040f081e31f363eac6d38551094e12220ecc145002a3e8c0ec80790006003c7ce81e103c63e6c7d592b7179107660a48f9f028a00547d181d91f660a0c1538fb10be601ac3e087c5100e20d437642558f4622b20ecc1491f3e051400a8fa3018a07647da864d14023eb412a82ff05e63eac7d381eb27563ec487080a30be6252a12ac0c503b23ed43268a011f5a051400a8fa300be076e915921f21c107660a280151f46017c06283012456487c87080651f5a001421c84a109121544736817b8ac23e6a0a4c145002a3e8c0ed81d903ba05ec7cd414581ae036c0a440b18c7602c47af84a7002a3e8c062848b091e37f421c84430aa23ebc274807d1d1605147cd8f711f56078c0f58f9d0b5e3ec42c98cd2816318ec06280b10b72122c21c828d1f5902c600a8fa305fe096412a8fab101e02c22dcc63b0b710a3600a8fa300be00e4870828d0f76095c23d886d00f2003c7ce921103c23e6a2dcc0151f4603142528fb30b721bcc7da417b9f563e7473c82ff06ea05ea425c36f1191206e27f84fb1f6a3ebc220926e901f4664035428d802a3e8c02f91f900f23e740f081e3051916e61418301103512c677682b8854f00547d181e903d63e6c9008faa851b192c7d541ed857231641e089ba826b126c09a414994e23e7a099c0d5273502c60f381e313523e6a00ac01501623d7c0a181ec816302c400a81db1f3e034c02d81e91f62079c7d5813300c6487c0a4938d1f4a13dc5eb414982860052058c0150182377c6ee803700723e847d6821704d2099c3b0838b02922efa00ac015054e3ecc0f6836902e23e7c0588fb51f3601740998afd04d201bc3b0865b1f4e036417b86f909623ea4146842b02720c6c3da87ea89633ed417b81711f3e03641b48133018a377c6ee837d06f63eac39d8425115220b442b8c57081e3ebc3c893bb1f610a9e57e92aa8163482c09980bd003e088c10b801500e612c42bc84ad051a3ecc31a93f1157100567cd8f5f016200547cd41598936035c09ac4f702fd02c67cf81dd1f56077c7d881d91f3a02c41348267241618ec1b48fb5097a13fc18187eb101e207406a884a81633e7c0ee8fab03b23e740998221043e3e941f483c503fe29bc3d28a6c802b3d7c09980d301623ed49058217043e3e847d2803700c61eec3e1847b0f6a04d47d58015054e16e209ac1e31bd239e409a40b19ebe034c09984f902b2244c0018005006e1ecc7d082f705fa02c47d38dfb1f49244e099815901a6244c031800f1561244e02d813301a6056446a91f91f3a0c0c0f18faa851b154406280bd094e497403941ed95fa099a099c1ed051a04ca0f6c267003e02f40998073042e07b47d0428d851a19541328fb300de3e9c14988c8851b02f48b782691f42007c03981ed89623ecc14688c882673d7c099916f04d23bcc1368fa112263e941b48bc105163ed403d82fd1f363ea41be81ed1f3e334406b81d91cf21eca099c39b1ebe377c6ee892d051e0a5c14a8fb11f423ea47d3917107060df41bd8369070a3e6c7d580151f3e076489c8f9d1cf20b2c25e8fa50fca1fac1e291d9026646340c4918b1f5e16448c08fb4925b07a40f581df1f3600547cf49139f42) (ReplayFast.packedGroup 6 0x19c02387bb1f5a11ec21c849f091a15442b085590abe3e6c8a9923304d504d609a92aa83db052400a912a83b713e47da84f509ee3ebc7d886610ab64e2a0aec29705163ecc7d0864f22dd0526136916f1f4200dc02d80c902823ea41458063243e09a47798cd11f4a2f5c62a8da282830da41c1837d070a0dec7cd80ad1f5504f613d80dd11ad025621c855280df099c1c68f9b06fa3ea41c382690ec20da431d80071bbe377490592ab15861b447da8fb300de13e44b886f71ebe00bc14b8031028a126c42588d50f861f147ce8819106a1a4428d861509ae02547d680a30a0216942674095893e15242374007812a3e6c003813d1f460dd47d58369002a106a09ec13d000d04260388259004713dc7d84007800e02547cd84f3028a03b408485011f5e01f43d940078056001c24480230ab63ec2011c1450056001c245863b091214dc2a880951f3604240768ddf1bba13dc9328079126e3e747d181050da1001e249815d22221f042538f5f000e3e8c0118fa701ba43849d38fad01674db47d94023805205040114007894e3d7c0ae91110f821fac8cd84930212076c0038fa70166008a003c4930212001c1418fb309420522003c00700cd076e13d880f000f001c12d415d812a3e6c0769210804702547cd810901da00ac01180151bbe37740638bd901923d7c90887b3222201e400187c11f3a019408281070926126c8878fb2828313e40ed413d805243b207fc5070a023ec42c98fae812b10447da84f901fe3e7409e81411f5e05740118015012a031c06484b51f46017c03c810901da00ac01489c923ee23dc0f68fa4827b05047d784111f6a025425a8fa301fe3e7403c8101021200ac31d863d2716122c7d99121140212a47d88fad027a3d7a0a5c1890b2231620a0c4111f6a13f40118015012a031c06481411f5612d47d1805f01fe3e7403c8101021203b41bf814b224210747d883c1238e46321bfc4111f6a13f4259815d0046005404a80c7019205047d584b51f4603fc7ce8103021203b401584910c760dfc60a8fb08823025408181011bbe377458186f286ff017c03c88b913920da48fb841d03470f048c6415d8046005404a80c702823eac25a8fa3020604040158ddf1bba0f147d9910f09523d7c13f8fa906fe24d204ac411096a3e8c0a2815d1f4a085427980bf02823eac02f80ff1f3a01e408480ed0a0e14042848fb11f5e3ed42c986b30fba068c04a83c1098a260c7af827f23263ea2208c14502ba3e9407f8f9d0206141c28085091f6216bc7d78fb50b261acc560415d8a0203fc7ce8079021213cc25a8fa300be27248fb80ed00523ebc15c83c1231a141c7d84141828214240a081030202377c6ee8b0302b90f1600a827d05063e9c5ec8f5e82bb00ac0a0841101fe3e740158101020605748fb83f901da00a47d884d11f5e46341e286dd1f49134662c84d10b6a16a2208c5691bc105760a0814501fe3e7425a8fa300be01e408181010212377c6ee89c909ee3ec427a8faf0ad22c0c9c54141828a3ed4208814101fe3e7403c8109096a3e8c02f86ef0fba0254953919b00561eb47d8815d0c7a3ecc9c5848d1f5e12842c984bf1f5905761fc84b51f46040407f80290dba3e948bd836902b91eb60158a288ddf040407f84ff09fa3ec47d79121271510467da863b0f5a1d840aec0ff1f3a0fe425a8fa300be01e4080810901da00ac01486dd1f4a08541e284110dde0dac45882ad1f520aec359815d1f5e3d7c27c89c911ee47dc13d81891f4e16449778c588f5b18ec7da80ff1f3a0fe425a8fa300be01e40818101021203b4015801d0052377c6ee873b0c121b747d283e9042a0f1437788b1055a0aec3598faf09f2272447b91f70312092c2c88fa1220a08bc7d88791189d1bbe03c810901da208491e91f72596062427e859122363eba36ec2b923860aca208c3f900be01e414d83c522f60fa45e1881524e24bf491586dd082112d609f84b48da3196c331873a83b7482c7da410983b600a413381db0da23ed417e8fa51f820c0c7d583dd1f3a00ac011801d202e0f04076801506d20e347cd81090a76456c88d8fb11f5e463446087f28bef17dc3c446d183b600a490546598cb21eb2111d1c324da0fa20edc023005200547d1830105e60be47da8fa71f4a076c15993410ddd076e7d183010a123ed209ec05b09ee05140ed4135826a377c6ee82210446084209ac02d09224e2c6f0848d0a0e3ebc7da807d027a3e8c252821f1f4a0bf410b8fa11f6205147d984a71ebe0a3c01b8134827b01f42838fb10926051402f8301094a3ecc37b813d1ebe05c45398f9e827b18f46fc40258c2218ec365802d0052007c00a8ddf1bba05140128f9b029e45e4243875f09023bb410e915318d63e947d08fa30da23d7c09e8d9e804b13e40a2863b005a377c6ee805d004a3e8c10f86550cc61fdc7d28fb300f60bf437b92a710da207444086e10d663ebc280911b09a214cc26b8a350a3500960a2820b004a0054180892d00f601f47d28faf043214047d08bd91ebe09d409e825c925b0c0402e84f9028a082c00a922b24e2098c1ba841b1f55244e02e805f170a3e6a464d21f00ba05145eb8fa50f76003c43682ff1f46198477940ad80ba051440d884b0f76487c23d8139242215440078817015a3ed2425c1451bbe37748708fad07fa)))) (q (q (ReplayFast.packedGroup 6 0x476413d81091f4a005409a8fab083610641b483c107ba096c7ce801301fe062209ac02501463e8c17980dd01623d7c02d85011f5e09ec2838fb11db620b42848fb50dfa107c4548dcd1f510426011802501463e8c17980b11ebe09ec06e805b002a01ec10a88f71dce48ac31d8823103a487c0348fad087204246fe91bb1f5e3ed435986fd23120ab437183ff11b23eaa084c0b11ebe00940518fa3092604f2034c039092e01a2011c4f71f6200940518fa305e603740588f5f04f6008c3258fab09f213d47da8faf010a266a011c007002a09840a78569004502d635e870881470094182801501463ecc4b880c706fe02c47af8fb30936009437f8295060a198423f870b1535028e32a8134804b02c47af8fa7004a3ecc0518fa30caa07b2051c01502f6028c27a825881473e9c0128fb301464b547da40a382f6005412c8fa7014602d47d282f9028a02c47af805b042a04220bdc0b51f4a085417c80b11ebe05147d380a300b613cc28085091f5e3ed4084c6b300f61f74953884910461b8414686f505760c8a05ac0b11ebe02d413a8fa123be3e9a05acfa7014600540848fa102f63e949078811247a02d40ec82599f5e021406341d982123e840bd8fa51f4e028c9078811247a02d40128fb3002a031c484864d1f6a1acc48540b5842a3e9c2808509016a3eba0bdcfa7004a3ecc0588f5f002a382c70092890a021bd47d68faf008f00e424b804682133e9c05180b11ebe005408487bb23ae367c8de8fa51f6a1424705410981623d7c0a287be816b3ed497a828c814700947d992d51f6a02d47d1863b021237f47d784fd00fa0c040588f5f00b60514051831f059646cc7d040a3828a00947d992d51f6a02d47d1863b021237f47d784fd00fa0c040588f5f1f4a08540518fad0872280424692ef05760a34411918502f5028e35984fd0072125c051843310e2148430a8940821300942528fb2816b18ec084402581623d7c012863b016a0972084c0b103da3d7a05ac02512e2005431e847d1f6900964b880b11ebe001c00a8ddf1bba07640128283051e0a5c05a8fa31f423ea40639171042e0e1414f837b177e3eb424c8fad1f563ed4283850108fe3ec427480a31ddd00960ec8fb512e200540128fa30212031a012c25903b23ed44b88015018e13cc0038501090611fc7d7825f00624424132802484bf01f40588f5f002a126c37b814500b6377c6ee8069008e1f0c3e2921f1f5a206441a86910a36185426b846f0a921b440bf881705fa3eac7d2838707b2105212cc0b11ebe096412ec1ed1f4509660ec8fb5002a04247058fa5028a483c8eb87bb01623d7c6d780b10ce9042618080b110263d7a05ac0b11ebe0a0c1478fa322de3e82058c109016202d47d140b184b23ecc0588fb50dda3e9c13b86ff04be3e8414481711f3e097444487b511523eac442927105e6083467f825a84bf042412c8fb301623ed43768fa704ee1bfc06e850922de3e8c02f82f304fa097444487b504be3e6c0388dfd091e3ebc2a884f517e1097608482591f6602c47da86ed1f4e09dc37f80dd0a120a4c038848a821309647d980b11f6a1bb47d386ff01ba25c4003863b0cc23e8c179827d021220c441b9271106a0974105820d1f42012c0178293887211047d68faf092a4e0a084c1091f4a02c47da86ed1f4e09647d986611f4609f4179865d0c7609dc37f80dd12e205c47cf80071bbe377418d825f062e10ac7cd82bb18563ea414982a71f410a4e0258219259a00bc1ab8ac2821302c47da86ed1f4e09647d986611f4609f4179863b04ee037408488f684ef02c47da81d98a1225c413b40b184b23ecc058863d1f4618ec05acafd04d102c612c8fb3016a02fc2808faf03b23e9c058847f0fae45947d684e91d164cc49f8849519ad02c636580b504b23ecc37b81d91f4e0a4c25380b11c9a3e8a149c1711f3e141c7d885f304b20a4c56f8acb27ae17f2149c5011f5e02fc12c8fb308fe1f5c8b293f109d23a2c9988aa683b302d42808faf00fa05c47cf85071f6217cc12c8fb30dee051427980bf0d960c1417b870b03b22b7c486847f0f6e459474541d9860a02fc12c8fb304fa0a247d18fa106fe11fc0fb40b584b23ecc4b880071bbe377405a85b91f4e09f414482931f463e847d4804b042e00bc21c8443088a4e441ab86d10e7609ac3b19290816b25c400a80b503b23e8c57e81711f3e0e0c7d5842509f209647d986f9060a1b2c385890f121a46221c1c2591f661be418286cb02e23e7c133870b06fa244c27c8fa9121e10ac8c441d984b23ecc4b881d902e23e7c2dc8fa701ba1be41c188a91f5613e4439438380be25c40038831105a49c462b825d237a3ebc1058fa10882012c017425f81ba05c47cf831b0856159a12cc14502e23e7c0af8f9b00ba10447d38b0704b23ed4254864d24de37f412f8faf1f623b6c2f98b0084b305d425484f908223e9c583814502e23e7c0af8f9b00ba3ea421582591f6217cc1c1880910021ed44368e4900f6003c13c8fa5188a3e8c1b4938c882305140af8f9b00ba039c3768fb509f212a40ba87d700e63ea47d0802117d63e8c1b783011b764ad21c1c0dd15c90dfe7d386ff01ba14242808fb51f5e09a410b821f1f423e94144882e83db05146ef8ddd22de3e8401b81ed0a1214047da8faf026a3ecc24d828f0dee) (q (ReplayFast.packedGroup 6 0x3a9a00ac7370e520e52009c4e31a71004600890a1058241da008c2c3057e41c2003c0db13dd0016003836900de3e8c0128f9b000a008c8b88fa11bb21862003c0b10022008c075806f1f4600140128f9b004602cc7d580071f4a376407f400781663eac0378fa3002600947cd80b11ebe004401180c9000e005410f80ad1f3a235401880371f420a7c16593688167008c0378fa3002600947cd80b11ebe001405b80c90606206c7da80630f7623248ff40ad87ba3b14716915d0b6e1432037c005002a0bfc17c8fab1f4a01bc2138f9c80df00947cd806f1f520dbc00282f91f4a008c1798fa7002602c47af80c912a623548888039006e1f047d68fa100d64a2424d8fb280df02b40128f9b01623d7c0088023019201bc7d087bf0f7a1fd401b800505fe3eac1798fa705f23e940098007002a0c8415d82cd1d9e0d24059813506d223547ce83dd1d8a47048ae41358ede0efa059c0b11ebe008c064806f1f421efc3de87f5000a0bcc7d382ff1f5602b419082bb041a004c01b82371f664fc449a80251f3602c47af8023019201bc7d087bf0f76475c23d800505fe3eac05f8ddf1bba0da41c0837902722ccc1fe85510c761242056c0b11ebe00447cf8023019201bc7d087bf0f8a20d400282f91f4a0bfc7d583011f6a0bcc7d380b7017e00546ef8ddd0dea1c0418e8fb30fd2126c456851f1f6217bc96292b10bd60de488b406f800a0bfc7d582f31f4e0be47d283011f6a008c00980251f3602c47af80c9002a3abc16583dd06423e743808fb30836126c1b488cf00d5004e0028023017e02ec0588f5f00263e8c179830105f20f1413a8fa71f6a3e947d98fa10e020b2c1904013800a02dc0588f5f00263eac17a83031f4e3ed4059814102ba3ea2009c0b1026a3d7a008c005004602c47af80e91f4e0bcc17a8fa31f56004c056828700223e82009c02301d23e9c00282f51f560bc47d282f71f6a0bcc7d18023019202fc05d80b11ebe001c6ef8ddd0cc243541c3838f258e15445d48c2d0f7500160098005004a3e6c01180c9017e02ec0588f5f09f23ed427b84f503b63ec47d78fa308824b147d59201078a3ecc252926e802700140128f9b0046032405f80bb01623d7c1b481db1f4613e427a8fb51f5e11048d283c51f6619342a984911f5a15448e690e08023085c0588f5f06fa3ea4148806f1f4d00160588f5f0022004c7d18005026b02b41be8fa905220a2c7d380ff9f42085c03740ad81623d7c13691711f420a3c1cd400f866e4df2002c01100263e8c00780251f36008c06480b11ebe016c8fc8005006e1ecc7d0836922e1003e0128f9b004603240588f5f002a01ec03c8003001e3e947ce806307ba1eec23d89172421004e0098011004a3e6c01180c901623d7c8d28369015a01ec03c88da815b00947cd8023019202fc0588f5f00b647e400280391cda3eb4051c551188d004e0088023019202fc05d80b11ebe016c13d83c504ea3e9c7d98fa1014621b43dd8012814701ec03c88f10145004e01180c9017e02c47af90e11f5a18bc02c88e50ade311a008c0251f36008c06480bf01623d7c02d8fab00223e9c0568fa306ea48041418a331f66004c7d040ad804a3e6c0588f5f004600447d380e91f3e02b47d591711f423834059c0b11ebe45c47d0803700460524064805b051e099c9c68fb304423e943298bd7243e212a008c0ad01623d7c008828704f604d47d082171f45004601180c901623d7c0128f9b1f5600449008fa2802302b40588f5f002200dc8b88fa0802302c47af805b004603248fc80ad1f5600947cd807b000600447d280b31f42086409a80ff0f76475c09e91711f4504f61ba825a826b02c47af827b04ce3e8a07fc023019202c40318f5e816702b40128f9b1f5602c47af828701663e8c1ba890081673814056cfab01fe3e8c05680b31f5a001c03d8fa5043e01f47d7802321be3e840078369004a3e6c06480b11ebe04d47d3921123324e6a09ac025004602c47af80e9028205da059c0ad001e000c1b480251f36008c06480b11ebe125c5588064815b008c06480b11ebe016c43687bb015a02cc7d38fad00d2300c1438fb3255a3e82059c0251f3602c47af802301920da405f80bb000e377c6ee80ad1f4e1ea47d4837b070a04247d08037050e05fc24d80b28213085c5df40ad804603240588f5f00b600947cd922b24060da4003801501d205247cf8761028212f40568fa91f3a0cf4309919481ff0da40128f9b1f56008c06480bf01623d7c02d920114660a0c13d8fa11f663e9c009c0a310da48ac3d987bb24e2004c87082631f5a18ec50040a3804600947cd80c901623d7c03d800f1f4a484494491111f5a1f0487040258ac2001c00a814f04c20da401180c9017e02c47af805b02b6311c0b08f9f1f5a3ea4075849721c216743dd921f1f5e215c8eb938b0fb218ec2528fb3052e00947d584211f9e102c7d1881707223ed2012c007002a05847d480b11ebe053c1308023017e311c0ad80eb0b3a3ebc3ec84a51f660a5c9c5863b1f5a032487087bb23ae0da41c683891f461fc45998fa51f423abc15883dd252d008e0848fa50106008c01280a31f460bcc0588f5f01ba016c00a80ff245601f47d78501018d03fe0848fa501060054063927101623d7c02d802501ba008c0518fa305e614047d7807d2596) (ReplayFast.packedGroup 6 0x108a0a9c17502be128c02684391296012c0a9818f0c3e122c061826b0ade0ca20edc2bd1fa9063e251804d1296012c57d843902d215bc244416988ea11c4361920882a7013425180730872128c94c804d279202ec05f9151091612241cb82650cb6473c29a404b8096085c0b482a500e6099c05d80bf22de1d844a5865b02a610e48a8802f091204fc0ed8535239e063a0a9c7610176012c50c8963066a054c1ae8a29099e473c5614963876e258c8ce43538aa6043c1a94a27944e1472548c6bf0e1129fe03b807d1f8929c60608dcf08311fae27c87ea94df0fb41f049a589722692527c30d06262d02519c4f509b61464513d2af01211e6e3cd8cb68a6b14d45e243a9944e0ea464c83ab14fd0ea61d483a7157528be3cd8a8a944f297c5fd83b317a10a968b78217095a289c50c804b02d605d4152833504cd28a63b08a24944f01c493d4a25866a0edc1cb453b8ee61cec29cc53b0a7200ba50cc04b049a18249c842a5854a0d843c28f54939b26ac4c983ad13c526ee6818baa914b229463e42a5842e0a9412683f106c126c66658795199d0c465758a3706222a324d4c50b0bd9260e27c86fd0a3d258e8a587850c61258607483248a97152c87f495390be21844348621093a09d4321491f8a621cea489c7f5123e244a4a5cbeb0caa00b4134494181ba12546db493781064402496c07910d921e60f183db280d20ce4198879139924965178a2708a22892480c601046224022e4c5cb0b923392479c74111e50dbe1b78f58923b434485486b3219d245e8638fef2146430c83e92a32079208e1b790328df301249dc46c98d922954117823115f106860d085b51046455a22cc4590df1244e01a8dda8a4301ec178922a8a1b1484286490f8b761c3427680e31215236636286a311b22d547fd490d83ca140c8af802b2655242e276926109cd24263c292dd0d2a0b6438649018cde188247ec3ad1ec523de2ba931e91e3450c90c923091cb03940fb48c181a2230246cc8d90c61236e0158021025d23666ae82430c71235e5a889cd021e30f246ac0590c5e2392464cbe10f262f7a419c87912c50c5606c8315106607e243cc87911922792467c793178d232620389b09183136c27a813a9173191c50048b18aea22262bd931c879f21341e7487987fe0fec4e048738f2e31fa438c737083d212e85586fd2179076619781d890930ebc48e42098a664bcc10485e10b51108617f82fb21110f2e2a38f0f08410d4e787835287870f0c1e544b18e5a1c94258410182023742258c7330e7212c218dc31b0b59068608281a0906f15fc2c2931c90631d4c3ab8c20905f04fc57944cd8e9e1332416c2f31cd114ae3a0852a9047132c9ca482180f64eba06ac0d5274d094e27c82528f5309ec3d4481b89b2371233ac7210ce902ce36380b2852f1af414b4815859e442a409c0e71481062e8e9818a90231afc551480f81964e5a404c0331f851fd60d392828ec7009c3b1433b8ece0cea2d9c5b31aad1fc634e88fc8fd7036495945e98a0617a23f4c34122311efe360814c8c2f13e430b47ad89e62862364c3490d911ea61828ed28ec7006c5c546f98b6a4212377c773222d0cee3a3833a8ddb1a0c99945cd99c233ac2e68ce68dcb489498546e38fb213b236ec0c504111b662808dfd0fb21564368910f18d505062d181408dab01548a446cd8b464412348c72b257119fe3c886e48ceb1ca439b872f0501054632581508ce71a1c3ab86010cd3095c321464b8d8e21e2320c26922de18f630686328b3b1af42ce461987ea4f82114c2650451159e2b390188c271f6412745b98d8e08122d2c7411c1d1676351870c8ad316ec2fe45679df2224a2a9c10f0a8d14de5d38925149e0ecc5b145218a42364436c8d968a431b3c36a8d8e8a1b36546ce86cd1b3513be2da86c30996117427744cf876e4dfc092914a899b181c36c8640898b323c08789e4896b11846e344a9a7861c3224cc07b24e9120e02b93ea884f18245974347868e2b0a210c32f06a5107e933839888232c74584440b8662237a1fed14b1462049415243c583d217aa13bd00f20a23f64814908709b630a2130c27704c10e6e833907906ea40921c8c4ad08dd0e161c281eb072210640ca850b0bda15d495843919ed2074a1c2c5b70b7a4ac21c1c32f18350dfe23090408637066c0d081e50b4d0b36166831b154d0df604382bf1fbd0d5e5618488865300a401692d3119a11d218dca93059a113454b431780ae2582166d29515250ab608789ec854f014c4b042978d4618ca14ac4fb1d0d0a4e229935c851f0cd41948cf2851b03e40ce4289809e02a2140cac3091909f65dc8bd084c7098c3348673152d09de7c482811b51098e54c867f15a909867c48da904fe09cc7c1425f846208341aa425d9f16125c856403f807e03340d48e810305096e36084cc84b31afc86c423787e2455c1b2421f866a0edc0928362842b0cd41db8dac841b3cac31041ed866a0edc78141db86f6099414f87b915422efa0ecc2311f9905fe3b3932482f71f6c8b4416187e2372a0aec6c10e1905260428dd6828b02142818eb6802300447f38fd9057a3f8a0a0c1e526c504f63958739072d04e639f91ea81ff01dc17882bf248902ce3b985b501631d0c77f40ad8d8a18da037c1791a1900de3ac931c804b07ac2f540238d8e))) (q (ReplayFast.packedGroup 6 0x4c440954713869a1c4c3b549e5a2ae0d7a2d9d0ef0b65133612b84cd13c92d8e5b08b518c0e19a2586c7730b620db2578c27b215526865788a85162626845af4af19e3227ce4f99401045e2bc24c1cc2505422c3248ec79318fd20c66428b0d193e2d5a08ecdb119b2047491b46d98eea1b62335c5c31239008e1fa802284ef19ac13b40dd81ba260a10bc74b1061011610b8044919b2be4466439b83c60e6a2a5c43d0a952be63058af894ff01e453f438987b212c2080c38902012d0602d91f8967b1dd490d4b3380b639c207fc0cf01fd0a3e3a1828e89d703cc2754b3184324da21bec30506f9011600f8044965f434c9bc4b1da7d24f7a094d0d3229d046e08d81288d0b1e4c34245a58d821692587c48522ad11de02b847685b70b6c71349fba25227ea2d6d13f1c3635120cbc1970b5a16ac39c93748b5b065c2d6455d87e215721f3cc7b0b550ed61da83e6961336047de8fc920752c1e7fd8dc682530fcc55f83670252455a347c98b0d1d19fe6958a8f07562f8227fc4ff0cfd2c0602a802e95ff14942aa4afd8f3e1e4c5f0484581f224521bbc839108a0dda347caa90d1e290252ac79919c90c6e2d8831a86a70cbc1a941b794aa1e5c524413787da1b043ba81b705ce0bac392920d026d2bee939866495f311749f1410382060e5a579c26507292b5e30484391b0911b622f846c88d311a49f1496b82ce17f20e2c1c51d2914be2e88ff6823b182c306811c88db1824236852e8d0b1e7c5b58f56838b4c7c2c481c4890f16c424341c5a63e15fc0e244878bba17f20e2c685263e199c243890f038a1a14333860915ae25aa575c1ff02ed2b5e342843916e1243e35e873f15464b9c4878ad70a0a37aa56bd0fd1be60b7412c490f95461cfc5b892dd0dd2242422e825915ae4b7a243c7670d0a04ac98f8487038a2dc421c8b7125ba016430487610d7a1cfc4b886671b0a25ac8a8826515464b9c487853b0dd248fc91144878ece1a14095931f038a121496e86670d7a1c3491f8b7100b21824243873f12e225ac9b98c3f121d2b963ce8ad092d71af48f8896b0c6519de39b87290ced2b7e3eb84788cef19041cc41c58f2619dc0e246dd817e1b7256bc6bd0eea1de4995841908f213b416d91b495932a8c35f8ac9121d24e63ba893895ab1e7c97d434b8eea0d2a564c6cb22651bb629c85ae8cf316c43c444298852292a125c02d0042092a09ec13d24cd19ae376866b0dda19e2560c0bd26ad062e044818a8a5f1d042978dee93171d9c4c547af8f5e0e52491c76712452ae620980c695631df43864aa98f261e7c54746858f261e7c5478685197504b635f890e823b04b408e4aa7887235f2307c6650a0e183a153c4e7054e13b2551c6bf0e092a860f580c6823b0474017434186822e5a54cc13f005d22ce1f88335231e0edc459835e952f29046624a938f2649f22e5c5cd0b9617446714a418f261e7c63741d3814a170c0e949258b762492514c2eb043a01441264a199586443a33cc67919e1269645a885d26d5258e093934292a70a8465a494b9296136c26c8fea929742fc26f8fec909f4cbc427481387ea204a1a5c743069524e69068164924b1b1c058491d8b72059248bc5250eaa18047a142bd857a4a72479cc5f10aa318a43fcb310b5520b60908e2290571d0c19a835690470af478c48138d8e029417642bd857a22fa335c6850cd62a6233cc679152d0f1e30184b90a4e114c4d288551e86224c1e393168f7f12e46fb453d805214f236cc3ef23b91a3666e8b3d19ed1a2635f90f687370f748dc42e985d220b2011c6c1014a0bb42d9831d0b86388c0ea801d0046140c264839b0f7e003c63d439b80520abc587436f87360dbc81190268abb0904362855c8cc71afc479465b9ef617cc7cb456788a218042b345e781e616440c145b387ea029436382ee8aef048489b44238b6217f213cc2791efd0db636080b086d70db41b5902c870f208c84d434b87d60962172c73b07be4e7213bc27705ca360c3438cfc85cb19ec3378cf684ef2a7456c866d15c10886300868712a5081626d85e6801b0034330894b0e16039c9f6418f90fe2b22008c0111e41055e5ff8a2b0b76093a00ec081127100467ff81ad034e3eea006c42302e20044110838702ea012c0b58363044200444b6817502a6252c025838d0cc200341c383690cb600741028157215e3fbc80d903120be0b0c61d4157840a055c0c79059202a40bc85984df1851081676a86d904ed063e1428205031e39ac81b90350db2137c37e84e915510816142900920c61bf41a58a50831f0174161828500ee10ac61d901f09f246220abcfe7000a3f447ec8fb908560a140ab401da662353c15240118442252c6a7804b044215dc24480bf00e6087c024801d0a0e03140a9896d0fb213a40b8894b0cc2198c0ba836926620a940c7815f072e09dc19e88370fc6004448b8537123a249414290a1216e1acc85a418f8fb209944b6804b05ca063c10282ef0f0617f40eb91c9033a16cc2c745778af615d46bd43299fde06b482f422184ce252c025815326620ca4244857b054a503c33088130aee196c11082108aef003496f4329817e290215ec82b058908163c38785040a3f02152c2a50aee1a3467a868f15ad0a961528d0127522baa152c6890d1a1a0454e418f8f021df402582ef0082) (q (ReplayFast.packedGroup 6 0x24163cf8793098a0e7c0b281c50ece232c51885752602326c54783f108a621547a98b1a91971d9c60e48a588a61512262c4c50f3e2472342c08b1ff1131626281650f3e1e4c55483b71786087c1f880af0d0a2c6c1178fd4898b1d9c5968165038a1e4c3b392ed0f3e4c042628453151e08c490a487187462e12308c3a11709068619b81a08453184411442178aa2085a09bc0bd026d0b9694382e489ff0c0c27f474981b629ca35ac7491149068604081a08c6b4dd42f5460d88a618922ffc2f7166d0f3e04080850b550a5e31a83cf0b1221c414b43cf9d2a0f3c48642978ece0a5c98e433b86761daa233c0d114650a5e3b38e9f121a1a3c3b386bd02560a5c52786a308b6119c2ff860d0e0a37ac365850b2212347c2b8833b0ed623a45b488cb0d6a493a424ca8707622d823a4c8490e9123fe48283b3075e23fa482c92107622412556c04f155924364868b57002a248a5b2c52924852d5e00a868f0ece4c6498087111ead2b9663d83f6945f1e7c5b283b1145d21c600a876715c90cfe39a872f10e108a619f8228927f05ac5ab46778cee18ca334c3f50cd11c46087871125261daa432c865127d289e0688a26862b0bd421283148807100c691430186024a025e6c1f118bd2f263af8b3c978f41e4847827121552ab615c8aac978b182c5d54bc3876e28c214bc29702552ef613287691d22050c20c4015802a18d696e8e94802b05943b38635002a0a5c74f46358f261d9c0b283b72686005431a8a31177a2a043b3931d0676112c3c3896b0b8e1e7c6478ff719352f069778708802b183430583b726862eac9348014977b258c0b246358c6a18dc35e86ae9773003c0b687da976f16c42d44bb58f322bba527c6a325b514e6186909e8623293c188428f8a720a3a5d4c0bd207d293e5278ccb149e2ea25d5c119024a00ba4d2c9a51e3111de63e8cc70972328a16dc05105b50d9623b8e4b06c92ea61878b1890fb21f486b4ba782ca30325cbc26b257a4ed2583c23d1aba2c1a5c5c16519f12a4e2c589ea8d1b2a4c3464b7b96f61e8c3d28d6c96f7329c3d08cb6800b3efc6c4800496e74c240534b698ece1e4c3cf9325249e12e463f401594e200521fdc0850176242a11ac3fb177a08d25b1c5b71ce90f861f0841b07c2078c88a48df9d661c12203cef70819100e46f84070806308a46fcbb507fe2f32235c46b11bd2d66852908105823fc21fdcc4d19620fec6074b5796e62da213ecc4104fa101c5dc8c2696a733043cc8d9496a31e4c65f4aada7b60b9a549ca93155a34da58acad510dd2bf6a018bcf07fe100c5db4aad889a114468b4a93889e114468345af92360a844a444d18bf602c20d9c5a90b5e1e0c0d984d08cf31dcc33c42938a4e0a4a53ed24d0b5129ee3ad877094771de43b9877700161ee451d416182c2090439b93b28c8f191c1084a5793361c2251bca370d0e2ce251ed0c309be3fba330c6611d6521de549887685f30be418082ff214d28ee2788c38940f19441ab45cd85960b42148cac322120d5a13fc291051609fc83245cb8b9617342e48cee93ab034c0fc49a19342126c24a8f9293433e6424b90c290b7216c44648f7940e1e5450548f388a2345480c46698ee619a2476c7931559214e72f92731bdd064e0c9802e82cb059457e423787e208dc7188241132e0d7c09288de8b7f16fc3a085b8905b1c542a2416582ca4b8211bc2410d8e0d9411b8737147508de1208e3106ca08dc39b8d2e82cb23dc0b2479b8d82020c52b474d8b1204aa35cd3410e1119a6362873f23b913363b991dc82cb1e7c0b2440b840620b20e8c96d17c60bba0dac2411c620fc44cb835f08b6119c8ab41659d2a1e4c33f8793121a4c7c0da81d10b1205943a6868f0ed6133464d88e91196223c3c986bd0e9a1a3c3b393010a4a44a470d844b02162dc4520840b0cd20d2c3448811247e12cc38486cb0d6a1ae43038b148cd323a4447933b11da21a43cd8c7914f61c5c334440b8d7a18dc00785ff081630da266c24125ba326c12088ed10d223a4447874d10a644a470d844b021623cc05641d18ece26bc0da931f02ca1d3434787670afe1dac47488ed1076223c43484cd03a23202266d3012252112c5b884cd270a2d8c51e44cd930a13344ee41d183a22d620dac1b50f2619fa0dacad5263e24343a6868f261a06d445b934713071624520490d8afe4c7a479c73702c1214e6438b5114f907469c289d482cb4c7c10185bd02ca0e7c429812107e6075c0e88e4502ee16244b6485390a6059246fc45d22ad20c657c90e71199059698f81650b120f3c74a479b911e149446f860718d24cec63c43cf8ece04aa0b2d31f0b7a080c3a6868f02ca0f3c47983f303a2262c3b588e9116e223c418890d1d464d1c3cd490d87e61d0c1a586bf0ad231cc20b890d001523ce0b2868f263e080c1e785890e9a1dac47488b7111e20c4711883b134120c629f8b97220e23ca1e7c74d0d1e042c09085890ed623a445b883b1e4e2d7c8838b5282cb4c7c2de82030e9a1a3c5ab883107e607440bc858916f615fc64281650ed630944c188e906620f3a418c68f263e1d345ab858916f61dac474883b0afe20c25bdc2031c4615fc5bd8b8b19092d5e0918121190a2d5c9df8a7c972f32146498c67267631da5c5cc7117a631821bfc6a306fd2e16118871a96d7) (ReplayFast.packedGroup 6 0x1b1439f864f0ace4b745b88695183a090c487857f0d6a449c23884e127f636f499d8851111a0c6c29b913b17320eba098c09f0aea027c2c586390852108c01f83b10d8a1cfc1cf864f0eaa111c27085250ace052433381c50cf60d044e68a530896043c2a9888d1132155c098867704560f2c53a8d1d0a5e30720a4c567013e162c214864f088e138431c8755007e0ec439f8423183a14bc68e81490c7e1ad4226916d1fed18fe3aa84e10ad2171c8f6863f113914be2dd85b10d6a0ebc226852e8293027c2c58c1d0c721d540a486b52676224c31fc8690c7e14da0a4c09f03fe108c01f858b07621b141038c1d0c721d542fc85370c7e231443d912d075e21fc59b81490d71159e04f858b0ace1e5460e44478afe027a1d8c3b10ce1027e223809f15a10d065aa82690681193e914922e89c346ac5be43af875e13821a0c6c50c62182c1a0463990922e8c6604567945e26ea1a0c6c50c6218e43948243068111265aa802f04862332081c1030e75108e4918422875f11241d78a468847108c38385670b1619063a68e9e8b3b4cec22688648847159c2ba84230ace1c1c2ce85890c9d108e2b385750845167654085668847159c2c5859d0b1210a491789cd0c8215fc35a842316f914368da92ef0bd9108e60e933b111a4c645a9850d113244b42e3842325a1190691789cd0ad215fc2e38b7d0a1b149498c850d16a5167638385670b163a7c103831f0d7a16747598708822b2aec5778aab158a045457340458d7a19049c4804504d11d1e94d8ff68e0f159c01f858b0ce11aa671d938b091a110c2d34111a716187c088467195b22e741d68cb8885328fc54e8b6f075a31b21d8c42907660ec45af464f8ec22dc434a92dd15ae01649c04567888e4c720a4ca73029114368a6810f1e29111e1cf843d1c0e27aa21ec03f1d390ff633a861f0c610a3e34b8770828718c431980590a69049e2e186c315d1024e5bd803f8126260c01f8f068127159c2ba88f312de159c19a803f0e86260c1cf850d012637241f888b3021604640928127146200b4115828f13ee232c0a182d7a602493c16b8964828716ec12c8671247e4b9c327928e812714342b388f3066a00fc4c18615073e024c0a1914b07fa05543b441439d3e1854115896f07d63ab42c48143266e3a342bf86150d1a34249808b572026493c4b28e8f011622f47f088750e0e4cec5a841438b120d741f5857f0f0e1e1412587ff20ea2934028814308322a62049c03f11e6260c1cf86150ace143419a874314621f6c6dc8963043e1dec08c874710a600bc147843d088e024c3f186eb1d3e1624408868d0d52420c83784770f321c1a354c22f1a1119c612c896b0d7e1dcc263450d8a1a159c01f8983045615fc2c48b0d260114362b3803f11e6260c30a839f146236e41f8850d0f0e1e1433888a10de6142c4b54671a5de16243568dea8a1b19c4354831106421432375cbb515191436375850c871b0e340df450d8a1a42da480c911124e0eb44ac48f3807e4c642b38589007e30744c189010ace00fc60e89830afe2df401f89830f322d44546823111e615d467449018f322d443438a8c919700fc74f4567807e4c7229ec10f156500fe2c5803e85170a2c1cccaed0f322a2a145c7950f462a3a01fc03f073e0a2c6e483f1178627ac3ae934b02aa0cd455a428b8b1a0a2a18bccb1075a2b4a145c75d073e16144f5934b0ee215ec333831705160e6429e8b6d075a319229ec4510a7a2e045c88221a0321d54110453d88a20eb46548c9108232404983901887332b2c55b856715290a2e1458aae862f4ffc1cc9409203a0e7c3ae87710cce15ec1d6831717a10e662c28b92862f08c4479428b96ee0eb4641428596d22b3a13fcb85119500fe2c6803f1a9e199c2c2857b17b209fc9ff8b9311e61e646a54279a03208861108892807f0e7c13c858512de0cd43ae873d0c2a08ac51887db1b721dec18b857b02ce05540b58a25073205ec8db8d2123ea27ac9a5841f04d214f42c8940b045e0a1414584111ece3de47c68f6f1eea113c079803e84f309e42c2857b073e1d743b88667179e2ef45ecd3ff0f4a2e4c4798bd18f2e326a5e7d409152a2abc4798ab6977b09fc1d68b6d170223cc5bb427f98ca320c4798c9084f318544f987a5031d04f63ae873d027a0e4a139c27304fe09e47be4273850a09cc1458f84970b1e845b4c79515a52cde2ed84c910fd0b5e16b88a4961b2d4c5ab8b37161a2d425abd3c519312cde6828d551b2a2c3633688f2955b34942298d409503162c74f49838ece2a0455681c50ece1e4c3cf931d1552326c58d822f0afe4c0447989828e8f2ef4429459b8e8e166a4f9c61513e50a3e3b9828e95d725b4039804d09e12a663b0915125b20e5c1328a989197232c5764a4d92da13c2424c849075e0ecc5264341868200ba556d31f0aea3a5498f8923161a0fc45e1822b073e3724093810b038a2bac3c98aac95d71d9c449885f1e32493a55ad16f0731193e3278d1d01252ab62d68c8f07662ad2523c3b3148d024e3b080930ed129ce06286f28287050c5754a4f82d605c47114a33a6524572490c5f3031d24360169314920b0c1497348ed8d9640e2465c797159d131614b84c515a90536556814c822b174408a44c5898a232c48e83b311d9232e98f8793098a059448289631195))))) (q (q (q (ReplayFast.packedGroup 6 0x16c7c380710fb1075607f80c90f76220428c84df09b6424484987d909464e5c7c34127a12a01dc27b80ff0192049c4368a5b1102164428c84d709b60752093c0ff00b63e1c038856112bd03fe24980bf01763b8c77280ff212e126c24a8f872122039c06f80e5009a10e4623897b21163f6c829848b0aa215842ac90950dfe17cc815805d041e0bd417b82f1211e4264844865716060f646f78126841f13dc03b80c90f6e296c26b84db0b22075688f9092824f0bd48b9908e81ff02fc97c8493019202fc05d8ee31dca426427c820f212a07548488a010872311c45c863b0c8e19442a885610ab240ac02e81271f0e03fc84580e301d23f6c82980770be60a74808854d00ae3694587823b25fe423c0d283030c9d0a760d689c7261508ee05e80bb202e454420e40ff80ba425484c80c9017a02ec37e80ff1fb6014c070901722a2414c20e908f266a13fa07fd0990dfa0bdc182909500ba13e406480bf1dc63b9403b918509fe207484786e1071242247eb80ff1dbe0874139412789f2032407380df01ca422c7ed905305ee01dc967812683ab083c84a84f90192125c7c380e701be03948458fdb20a61bf426f81d50be6364a107c4f9092603244bd93bd2122424c24b807d09b23e1c0b880e701be057c829908b1fb640ac0ea82f700ba4b3a0fdc15f2055049e02681d509ae136c849843b024e11c42a6901083ab48e40e9c16b2021049e09391770c5e419a0e8d2852111064e0d281a9209203e41e8418b9dae423a0b7c80f1f0d049e239848309ae028691c901080df075414d806e81270e84521403da1ce0052009c0090d8a1cfc87e82dd01250026397802322ea1dcc3ba86c5007a4ecc2348631045609042258461014248fc009896d08f21e3c21786ff12f600246948c4913fe0d4c5c440a18ef602849fe91d081431dcc88d800b031645c414f803f0f6100f63bc86c5014200f431782d309e100f63ba80a11f82008c8ba92210ef61dcc399872f0e4e1cc426b86c5057605bc230845d03a21b5c38f805f024e0bbc26a8089007a4c1418087d4824f1dd47e0871f00be0aec167878f04e2185c93787d481431cbc697877b0ee61dd401186c5057602841768e51056a004c5f18b43001602243c687d30dae134c1fc92e30632083c27a829d0be21acc17e805d0931028636287730ef218bc88d84e680471cfc1fa80a50046388c0e980f90c963fd433481272352031451d4023814a170c1fa86c503f602847b58f371e3a117422481d5004608ec2a9819103262824282900521de28e45b54023804616ca224cf6b08ba1b142e18f1d022e112427786a116d513be3628f6b08ba170c78e81170aa616ca0c9ca3309de064a338c6230ca721d4416464f81a624a20b7c73f0c6e1ddc39d416391ca058c0b783668c870cdc1f04641a43e203a31fc5a326f50e1e03d89c486d74f041b58386870b45841c2451b8dee146a31cc5910bc5181e34586070cfa1fec57b460795b219f459c45c78c121a5c3ac91711b0916be10f80728b3b2954631456784862c722abc0bf0d7a0c7c3844553848608ec017454b807e26ba2a3d01707d114e635e870522b215fc2c48de68a6f0fdc9ad83e8843b1cec10e810521bd14be069806a89c3036c37d447784da194c3fb444793e650045af822d162509ce1398b16887b3e547cb85931eed108e8dd870487ff32a43cb8cc287b70a841628db526d502a61f883bf135e22c41fa87870f0a1f64247861f091a139c05f802117de02a44a543af8fb2187c273438d8cde180432143618c9a3aca1a0c4f509b222ba19fc3db1ce90c6e0628c46851f44dc892824c848b02f4193423da28a29da10ac7a5151d04c69c683e0820702ec9b8899f064d027e53c8799153d024e36190d8807f024c060803f0eea021420c800a807f024c04f803f14e2085201fc09f0126373c01f81310b1629c40818e3112ba04769b88083122225644bf8949123604741ff853882634c7409887610126027c061839f1f1e20aa098c0930186030404f8a71066a02ec1cf912b072a1d7498e4103920e25441d98976813f024c04f858b020504762d78978820723fc4804093916204c41cf811d012609141d78b710d2a040c3ba8b3f0f7246dc23c4103823a1d84122860902620cd43a1809325ba2dc402c823d0a760e7c72d8bbf0a961fa4081913700960e32122c03f02620474049936f067d024e1cf811d0ec2024c1478e9e81273a7c2c58092823b04c418d8361023a09142118340822b2b845738607022910a635e83ca868304c41cf831b06823a7c35e83af0795108e1a081190b122c1c6bd43b186964c7208ec3b10b120d841cf813106360ebc08e834114621e144b1812516b60f2c35743b998da323463e89e319322c6423b859c823b04c41cf8a310f0e1e1418d801506c20d0408e81250232357431b844b263a25ac2e3810b26020ee4211888d0a8d108e44c87991aaa47b46ca43b98e8e32621b0c31b02620cd41cf83b106c21e141d7858907720f2e2478eb317810ee61a08e9e87630d0498e43af87e209045184341863604c41dc8a92867f0cfc1a0886e863700fc18d8b1486830ecc97d433f95b61e4c56c431b8b1610f2098c09f0b1204c20a4c729067d04c604f858b026200fc32083b0826304c42ba809e826300fc04f858b076204c430484290846) (q (ReplayFast.packedGroup 6 0x324046908b01ce3e1c02d806717ad02360008071034a041405e819b07be422403d8879211e1084034909501920c1415f808d1f0e039482985f301ba36aa046c069212a13dc00087370e5a1ce407f80c91dc63b94030805b006637c4460813b04e6424c26f821d212101c6034909509ee03fc06480711fb6026482980e501d23e1c845815b205602349d080a320910236019805b00ee1fcc8fb921f0f9a272440483070119028e074908b01ca3e1c07f8193113d02660388fdb00d2425427b80ff019217cc0b79091013202fc051416f89be2de449e40dd80d242542f984f701fe200440588ab106a175445687910dea395c84c40998ba6211c40581f480e301a484a80e120a617cc071908b01be3e1c07f80c9017e07d4402880b243e20d49e5816f01ba4244500864d213101a600080ff0192156c0c0905312f642440388f87279600e43dd87bd0f8202e4923880703164124034893d03e607d47ed85ef01c62ea48458591084a060c84780f3047501a62ad8ca100d23f6c0c09053031641240d39011009e000407d897b212201c47c393cb0f76218c04c80bb0b2212fc849844122ae20dc7a5418b92f642440388f8727961eec4318099000202f4082819d25ca0752034c97b212206040388f8727961eec431809920a6000405e81a900d241248498105033a026e2c884be80e3060482980df1fb601c40d681d280e325ec84880df1fb60264000855b127a1f1c05c8071020221e4650902b0bce4122038c0e70132060407f8071050d02664bd90910302414c07f81a50132026c07380df21163f6c9d684df127a274c3e8883504a642641c2908f084a129c62f409b813241240d2897b212200042ad818120a603fc0648f87279600e44eb87bb0f8207cc7ed80b9100e038c0fa908b0bde10945d4908f0b2204040c180f3205502660d2897b2122000439b872d0e720324771818b1f0e016c9e589d7243e3f6c07180990136422c172917d2112424c27a8520831706944bd90910302414c07f80c901ce037c8458fdb09be24f43e687d1100e20d41299099070a062a143d08b20a6273c847423b820240aa034c1ad00d1060611d9091017602fc75d908b017a09bc7ed80e51f0e060426b84db212610ec9a6418181fe203c3de9247006600043968739019202ec7718ee50302450c04782bb057e064c83381a52112412410d805912620adc0d5901708be0cdc46d9010847702ec05f8ebb211602f41378fdb01ca3e1c000872d0e7203fc0648ee31dca137c11d904913ae06040d582bb0586404483380fb00aa1b5449884310c2a47ba11dc0bd017e09bc7ed84df01763aec84580e51f0e03fc0c9818083ab16440ea419380021cdc39687391dc60aec15f819283ab12fc849419385ca42220b7cf8701fe203c2978fdb01c6325a06ac4f5212501a60c99010808f0a348244001800203fc05f8ee31dca25ec2ad909101aa425c0348fdb01be038c7c38c972116300c37f87c3008e2064849938b0c761a3c34940699dca3b8c05f800101aa425c4bd90910ab603fc06484df02de422c0738f8700d2083c84c81d52716424c9c186f50de1083e27c851a83ab424426f800101fe03247718ee5160626cc84984f50a3217bc560416f800225ec84884df010e3b9477180bf01aa425c2ad80ff060a1bfc0ea84a71f0e03ac64b816f0bf243ec02384f9212642649c5859f1605075671d835709ca197438540d58ab612945038e3a800302fc05e8ee31dca425427b80010be6414c072826f01d23e1c7ed908b01aa05bc25281d5140e123a0eac4a50abe156450c416f81fe032484b823b0dfe39fa06ac001017a02fc84a85f320a609bc7ed84d709b61fe484940a189ae137c6f2843b212101a6442806781fe1902000d09509ee000405090930882019c7ed80df01c63e1c84582f705e2083c84c9089110a379490f809d09c60b44848827300d1019e84a84f701fe019c3e587d1243e20d4107908b01ce05ba033d0950002028484984410176019c7c380e701ca422c82982f705e242648448de509ae446c8a192390b6a419c808900704322c02033c0a1212613dc07f80c9017e03543dd87c5115620d428c84d709be447c033909081ab03fc40740a189ee03fc0ea88851106487c43385d7248e028484580e301ce05bc7ed40a181fe3b8c77282f505ee0bc48479099211203547ed84db2286419c10c82b52122025402c823b1f0e039414380a120a50ad625f893d0b22164c0d2839b20910a1e05f80bb0872128c017848b2226195c6d2423b8f52202206ac0ff01be3e1c11d80d5212d08ee84c80ff0cce0254848803909b201a4219881b08ae0a1c4d241d581fe032428c84db09b23f6c84880e321160bdc0ea4001a12a13dc0008fdb01be038c070908b041e3e1c82980ff0192000e02d88851102487c003800300c9083e07f80c90a3e037456e86f52132425c3268b4c8003425427b80ff019202fc03b80012056017443687dd1102211c28c84d709be136c8489093223e019e2c880a30ba5000603b909509ee032405f80bb0002414c07284091f0e422c02d89ef00cd075656e9099024f025484b4067806603fc06487bb1102019c28c80dd0f52137c84c80952121000603b909509ee03fc093855103aa001c02d80011f0e039c845820f2126119c15d82c3057e419c1689088841f) (ReplayFast.packedGroup 6 0x16249de408d811a0004035828909ae013c21c849f014211d401480ed01ee03e4815904901ba02ec0b4408d8032000403582890b7634847718ee505c501e62c4801880ef01ac00c85ef011a4f2c36d88ae80d700642f781a500d63f6c0e1905300f2424406d81f5100a487c9e580768123135c27180d50a3101e60358fdb0386024400c406b803201ac8488079012102660658947101d02464bd90f280f3080c00c406b82d606944eb8f868073203c06589ca80470c9c845400381b622144438003243e201c407806b274a27547ed830920ce48fc84540198046124c000857902ce05ac0aa90531f0e40ac02d849f094a424484b93cb12e21eec3e1921f10c61ed401c9095005e412403c80192116325c37f88a9211e1fac4cd909880734f2c3e288350f82201c06d85f309ee07d445781a5011900be283814103ca424c04d85e480334f2c3de880d0f7611ec4b8803900b6036c0008ee31dca01e407993a3097a1d5c048800710da425427c84f52132424c4cd8b050882423c1b880990032082c0178055023e419c04689a6813310d421b88dc81234f2c3dd847b097a1f1441a87c1100e00e400080b70122423c27085f3212a141c55040918002100421081f3034a06a47ed82cf1a4101c67c3921f101e01ac7ed8c9717060982011c0a301fa008c06f80708047008c848808d8002135c14484df1fb501c607e8155205603842bd859d00e233545e689e680e3008c8488551013201c42a8812502d63e1c01190910072034c03287bd101a1eec43180fd021611542928543111a22643ec9093011a41240d080910b9613ec92540918aa23b8c772909523b639042d0874516064434307408d90c611ec25e82950eae476a038c07101fa055481580e10af6236c000816b1f0e008c848803900b6042c04693cb0b3a1eec3de847b101a03fc02782891e9633ec26b80ed2092484403c87570122218c219881b097e115c22a87a70c06149c89f83331e7503fe84893cb0f8a20d43dd886301a63f6c26f87d91afa424c27490992706206c3678cda81fb05ac7c380e1004642440d280fd13ae3f6a07ec08d034a07bc0008ee5039206ec0e5904901fa01e4272816b01b600047718ee51f0e016c01c93cb03e61eec3e0880703ea143c436830b21160b7c19240fd84b624ba070c87701bf008c046909080670cb41bb8e288047015c0388ee31dca10fc21c847109ae00cc8248023014200a407680fb01ee40ac06e8609133a36943ac858e81bb10e46fe848d09164a3447590930aa213cc84a93a30b261f948ec85d70312130c1e082b91fad02ee07e80fb08723b8c7728627221a36942af848c814325c402b843f087211c4361800125fe20c48ab90e7007a08dc1af8d210f0e4f9434b869506220c84845402380e2015c21c8471087e170c9fc811700e2015c21f8439005e35740388057087e10e42388023034a00cc8248ee31dca25ec0b5815502ce42547c3902b20a6034c27580a111aa086c108861f0b1e1d6456b40a18f8200048338133063e422a019c07100ae10fc21c84710d863b8c77280f90066028409740338102357421c915721ce084418d80328143170c0de40718b0615bc0384099886602463ec9092811b125c03bc16b1f0d01c62a690910a7e05ac3ec8f872126125c01c93cb09b210cc8f387bc80d310840ac40679f0e016c8458077012a235484c906704e64e4a023c15b205500ce55f87db033500060238fdb01be3e1c02d80e3211601a484a803320a617cc03884f7000203fc06480bd011a422403382bb05a609cc29783150f761f043e2908f100e20d419f81f9115a4124185892c811b016c2f984f700f60bc441085210e92201c90f81f9062614ba033c0471fb6037c7c3805b01c6422c03490950066414c2f984f700021cdc396873901923b8c11282b705ca0f64824908f00f21fb2023c069212a00cc82985f309ee03fc06480670a32221c40381f5011a4044019905300e202f40d281a9008d019e26f80672121023603490950066414c2f984f701fe032401d81ad02de42440338b79011d019e03880bf09ae136c8d390928067000405f80bd04de03a47ed908b011a404403387f300660aec15f81932112412411282b7035603c447a403380ce1f2c05e80bf04de3f6c0728f87006601c40648b87040a0244848909309ae469a033c0bd017e09bc7ed80e500ce3e1a046c0bd017e09bc7ed80e51f0e00cc07480010e5a1ce407f80bb1dc63b9407d808d0132086c1ac86d50862028464b824d048e185431782bb2122137c5c3882908ad028600080bd017e09bc7ed807701ca3e1c01980e9211601a484a84f701fe37c417a82f1211e0e248444099817a02fc1378fdb00ee03947c3803301d2422c034909509ee03fc064827320ce20246f882c30f7a0bdc9239099040a02440509092811b03a484580bd017e09bc7ed80e51f0e03fc02a805704e6419c8488809058648b2038c59100e2023482480991fb606ac80881a90147059c829409980d2000439c8591011a16a42da87870f0649fc8248071034a038482981a7202203ec9db8f4b06b20cdc19c814c811b01c40d28069212a13dc00080bd020a21e40cd908f07be42240468fdb01be038c0708f872116414c41085f3084a201c4ea408d800201c40d28879211e041405e819b07be4224034909509ee))) (q (ReplayFast.packedGroup 6 0x480c4028514810300648088071212200ec040409180c63f6c00082fd21120b3c192408d803240440778071212200742f980db0006424c27d851d110a221c9018807261648440fc855106d21004623932d211d01e600c901100e2424401d801d0be6036c001909309f601f42ff909900f21474442920301034c2c2a88aa680f301c484886ff024d01c601d80631fb600742f98003212601dc01c403b803a17cc00190930076424403b84a71f0d00ee24980631fb600742f980db000212b42558071100a22140fa81a50122310a00ec01d212900e64b68f86805f175c31c84be803b07bc001909300fa0064808897b0ab64244021843301b613d426c801d0926129c2528f87212e01dc9e591ef0bde1eec3e2861b0172218c41a9067005e4e0c4a090490d02422c2e680f106b62d0459982a32111007600c855b12f6141c2448443003a153c011401d8ab6141c24480210032000403983c502ed000e00c9011003a414c00180391fb5000e01d8081034a22c403c801d20a600ec84a85f309ee036c26b8a350fb2146425380031f0d00ee00e9053003240449de88bb0926129c8248f8726b2164401d4081803a414c06d909501024c4a03cc0790ab601e400e90530032404451a911f0fb245f42c884a720924d647c34079803a414c06d8079212242542f9808103ea07e40d28bff1f0e125c0018254810301e484888051002487c04093cb1f0e129c3ec401d80f242440428001011a05c47c3805b01ae4f2c3dd80b9008e140422087d9094a425c0ad902b018e051400e81dd212a4124778908f09ee24b4202814a808f006480880ef008d023603c909101021eec9e5808c810311ec05b4079813602647ed40638032404401cc1ad007100ee283844118b100e600c901100c6036406e80f120920204051805901963e1c01c908b0076425c64b849b0dfe231c4c88a9b05760afc5d9908908b6046c966403b8072422c0658f8701b2028c02c801920220374078904901de40ac317803b113e0aec15f81d0807701640408ee31dca124c2b0843911aa12347228549105d00e6065801920220374077902b01b2018c07682bb0072124c2b084391fe6122201cc0cb01da0aec7c380d90032404406e80f12092018c01d803909ae136c849843b0c7e425403c896120a5028e06c80d300c6028c06f80ed9f0e006480880dd01de40ac06c8063113e124c2b080e18872490424440df8576000419180a281bb036403180d10032404401d80cb1f0e037484984db1d1200e43e5849309361f849018439212e044c29f80b711aa122492080a281bb026406c40cb81b205c48298019202225ec06e9095019617cc84984db12d10366068909113ae24f47c387cd100e05c482985f503e9018e03180d901bb034400c90110076129c2b0902b016e03bc3f292470fbe24f404781132122135c29f804d1265036603186f501a20064808803b094e1f6484984db09ea023c3e387d110c620d428e80d902e225ec82985f3212903662f784a70fb2424c84884bf0b22178c84a85f301ab05c482940d3800224aa031c019202200ec7c389d72122018c01c84db2126026604c80cb893e1f62031cf8713ae424437a80d10926126c0318439212e424c3d68e8909b61f2c3e89203106a14742f780b70c3e1a6c05dc8370b1d02de00c90110aa21584985902a81473e1c833908b04e62d1204dc4e30ff1026624f843b0aa2006480880630ac240ac98587e52222491c3e0880f1f0e01340b890530ade492491c4079803240440d685f30131018e031909500f2124c28087d90146447c2c885510032404400084f70ac240ac37285f30a22026c8298fdb0372310a051c4930fb2154428084d709c63f6c04d80a18ac240aa04dc0192022000498587e5003a491c91c905280f3018c249843b0a023b7c3ec406389264ef202ec0d91dad008e000805d1256017421c85ef003240447c3803501ae127c24480c509e6008c84b849b1b4201e2011c05d0872127c3ec909300fe1224279861f1f0e035c00c9011006a17bc00088d5004643e44428883243e491c031827301363f6c02983270d2a11d204dc0192022289c91c82bb2272414a011c05d0872127c6be909900021bd437e802280ff135c26d847100a63f6a03cc9710002147c37b847d213101762f780192022424403c805d1f0e4f2c06b80770f82424c40387d9094a01fc27b90950bf207948299049034e07d203fd0971f0e4f2c3e288350bde035c24b851f15ba1bd4122908a80bb42442f780192022129c3ec909300fa13d426c817120a6057c06d896920563f6c02e8157034a07d449488031016175c41a881b0a3a1b4c37a8d43213101e684885ef00f217e484a84f700fe02360b88f8680ff4f2c03b87c5212620d445784d70ff101e684885ef20a601e47c38077212616243ec4079894e1f640fd90912126136427a807d01b617bc00c9011000201744b48fdb00fe055c0d281f51252200c40585d7106a031c40d851d0a121b4c84c4077a7961b6c1a0406ba1ce04ba00cc06b00323b8c772808d00f201dc84880570a9a10e4050843f1c0603ec2dd86c30dc64f94304899c80ef01e40b58f8700ee13dc27a9095277a424a046c019000201ac14485bb1a4202342be856b0a9a184a046c019000201ac14485bb1a4205ac7c3808d2122093c03b84f7212a) (q (ReplayFast.packedGroup 6 0x411c7ec87f5030a48e2048c1650cce024404b854b077e026c8228fd50356403204bc69b235a465a048c701012203ac04b409b9356286c50889bf277e264a04cc6bf0e12019404c8935063d026635f87050b6a025483a870917c602043b9803700fe01f463d84cb0d9a0194038808d07d2151c1a28057013203a409a8d6281331afc38285b520ea1c245f1809701320e7c8cb8176813304d41b7904520f241b483f90251f0203cc06b80f4812f053c2ba82090022103204ac0810d7e16d43b9803700fe01f463d84cb0d9a025c04a92c507d20d145dd409780fe1afc2da8773006e01f463d84cb0d9a019c3c484c900ca01c4046833d14422ae4984809701c608a43b0853b270e1914384409580ca1afc01b8071145601fc04085b50ee601f463d808d0132038c67680952205026603286bf006e01c4515807f010216d43b9807d18f6132c36680670f1202349c392c50a8e025c0278095a32e024609a8176810316d435f803700fe1dcc03e8c7b09961b340338789136613240328071011a0f042ee81eb03d2077c8da8a2107d20594396873706861fdc9c387090de61a6c2a583bf0c0e020451585968103000c04880811302411483c906d20e61f3c7ea4081885a020437c85968123416c82790552042415c7e5837504e20ba2046c6bf0b6a0fea040c18f03e2111a03fc6bf0b6a13b4273803700ca01c448580e30e12025438640798d7e13b4984890a80e3065484e80678f021c9488a403780fe0f4c3c080670b6a1afc03c8071136600dc03284c90ee602042c18091056646d4776808d0afe17aa048c773099226cc54885630de5020603f83ef00ce16d435f8079006e019426584c9010202f48da82b3003e029c4f4801f0b6a11d483a40818b6a1afc03f878100ce01e403889b3006e019426584c9010102363af875b0d59020604187730566007c7768d33018e1afc2da870901c6238c83a407f8ee6198c2da86bf00ce019403c87890e4a01c49ba93510992382c01b84cb0e4a337c00f86bf11c641d40718b730c9a1c2203ec74323c101c63b980710b5101e63b983d70b461e243a18c7a806f1afc03384cb099216d403c8037154607f42ee92e7126e038c6239074806f019403385b50d7e132c03c89b30566089426487730e1a37ac03e848114fa4dd43c080371dd901f61138225003e019493685b50ee601f470585eb01c614ac0b4907480fb178401b8d8480f31dcc0d9807198f61c8c8f040678d7e48ec2da80650d7e019c36c890b0d7e019c2da87730f120f5c625852d0e560f4c071938709ce12ac153406f8c0e1e7c22340678d7e48ec3918b9b00ca16d435f890b09ce038c04b86bf0e1a1d04159802d11c5019635f85b50ee60fb40338065032e1e24020806f05de0b9c04e89370e1101be03286bf0b6a0fb43b987891e7202cc033806f05a648ea037c0410e4a0fb43cd86bf05d629bc04e8a5680d30e3c933406580ce0fb435f85b50ee6168c26480690f120fb4392804126ea4454705809d00c901a603384c90b4602141f686bf068a4dd488a8e0b2682027417785b50ee63ce405992c080cf019c2da877307da1afc86d85a680cf02cc63d406587da1afc17582ef20ea0abc86f4063807e283202dc03f0f2e2f82029cb4b04ae2942023ca71023900ee0878a028073170c1fa80a500de204a01ac79714c500be61083a7199d008e1f591df0c850076913938f00b224ca00cc4a10c3d001e4a58aab04ae2fba000c01709260064808801d1f0e00d400390530006424c03e8001094a127c84b909101ae4f2c26c8971086647bc3dd87c50c36218c41a9067097e4e0c4a0820f0b221a0484590990b9a1f9c2848ebf212a01a484740178046005c848801d1f0e02dc88887c12795008e0019093002e424400e8f87092e4f2c03b87bb0f7a17bc431802f097e172484a40178872008c2a884891afa187c0039053008e056c2839095003a3e1c06b909909e618ec00c9011006a016c001909300fa40ac01c801721161bf417b84ff16821ecc8478c9704e60da49298c9d0c5e0164158828e807300747c380d72132016c001909300fa006480890891fae0e1c17e921f230a4b2c928881d0bae1b9c37085d10a26130a00bc507212a40ac00e8f8701ae4264062805b0006424c03e8019202200e43dd921f08f602e440b8017211e0da464e84150346412201cc507212a00747c380d70c760064808803500b6000c849807d24a200e4847830309fe1bd42898ff3102a0aec9408fda8073031420c883d2659008e00c9011003a3e1c02d80032126000401c8095213213f406b80230ac240ac05b80ef0fca480c73e8387248e0bdc844908b063e0aec16782051fb5008e01180390872007430f848901761a6c34b8585087e014c7ed924100cd008e458857f004500e684b801d1f0e126c2ce80a1003a3e1c84b849b0032404401a80d700ca1eec23d930a803b0354003c0631fb601c48488001000e135c621805301560fd401d800321263b9421c807f08e6170409c400780c63f6c01d800700b600e2003c01d0be6036c001909309f601f403c80070f6e200428a407980c63f6c0389091007600742f980db0006424c27d80792056020484c82f705fa422c844809124c61bd40d2851d0bbe07d2040c4390ac235f203cc01d0be6036c03c908b011a1bd404890990102) (ReplayFast.packedGroup 6 0x256189830d1669024601f8416811f0fd43c181c0811b180443882310cde3cba044cb9700010216087808184620d5412f8653108101fe1188f3e80132dc424f800880d701ac4f24033874200ca03ec03f075101ee01f867e80f300fc53440478d06284a00ec6090e7e1b145aa8017090a2f22004c6970d7a011c5b8800908be0072038c799179501a65ea8799181d015e3b887290eb6015c318406785961c3202bc49f07f9013e362870c809b1c445c940478d364b7457c85c6808b011401f8a6326be2922022c03f136e2f541d68b46808708cc301832f05424a2c69f8d61107e20e402181cf10d6496496482c50d6e1aec4a180cf0356137418184fd246900560878b9280270ef474c40098b8e4822003c5bb0b71001600285b10026013c02380050d461a542d886a8800b004c00a804700ce43cc004857f0d2a16246fe86a10d7a15d4246848f0c3e00ac01080bf018a015c9ec831f033a09042a588db000a252c21689d10f3e27c2002c0470d2a1624009801500ce15d4246857f21e61af4004848f00ae02fc010831f0482236c350854b0b9a08ac9ec84f3018a00ac30f86750bfa1e1c6fe8007008a022433383bf033a043403e8005067623a441d888f009a01ec520404d94fe1e4c4fe89670099001666288d3000a125c7b04067816a162403c80478d7a011c31880090afe162400b8932809b00147b08b091dee4f2c06b82ff23e5011e30485890aea19d200bd1a30c65001e2c480090d7a1cfc00380170c664b6c39787370e5201342bf8a60802f001c2c48ade800f162435e8695000e07dc3eb8de2800f1a542c485750c3e005400985fd0f0e05ac0ba836702be00243bc86950d420a5c5a986bd269216244b6873f0c6e1cd4394814926ee152c0038016802b15d400a86a30d2a38ea00ac575002a1af4033804700124d5435e873f018a07ac0058deb121217da023c5750d7a14340348695008d01a62ba850d08f1019e6509102808f1c2453989a8802b22c406180c10bd90026009856900121a842b9858714722be4285848880131d34004837f002615a496e8e408013004c2b48f330b761af439f80090ef600542768689098e10ec4d986cd0a0618ac3178059090e000c97391031bd6019c8b48def07ee0594154835d1dee234a00ac0090b761af417080148013004c2b485bb0d7a1cfc33c8789098e002400ad23f00d21c32009c6bd0e7e004c02380710d4618bc00a85bb0d1223843c4812b001201a200ac5fb002901f639f841906f20e0448f911480f71e4c5bf85ad2676235c9458b74802b005435e80710e121a8c03cc57506c1005603880130d46239431786950d7a1bd42f785cd0e024e2416d8079002a3ce203cc773168646c470987c90f1a135438f935509be1b7c03d80d100be1eda038c0130d7a1cfc2fd870d00e244e416c8d1d0f1246bc29c800a80e31af438685fb002644e4033c2d9001204e2023c6bd0d42011c3188a3900ce46c400585050f71019e35086bd0bf61c3407480131b0e0b6418f40478d42004c35e872f0bf61c346c3801585b244e2009c58b0d7a080c0ff8013002a019c1cf803f00c61f6c15484170b1205c42fc85750afe059c25b836309a21ce439b8be7008e1bac31b8bb708d60e9c1dc4067a5ba004c35e858902e205cc2ba87b109a20f2a032c77500f9015e30f86750c6d004e02b854b0d7a1c242fc81ff040e080c0b885fb02e615d40ad857f002644e496e829716a61ec479c86bd0e0a1a8c384873f1a3a0b7420c804500020e4c05482570ff2187c4a58aaa8027152c3d88f390d7a1c24799806526821404009406595ca242a02bc5890aea4b7475940518c1618da027c5d90bf900de5788f90806b268c6924011809e0144007400380ca1afc2da877300fa004402b824918a61cfc79c93e700060f3c63d83e70b4e31441ea872b0a6618bc0848ad700f1009601a8a6a800716d43b9801100ca1afc03e805704923ce40018c510c5e11e491f84ec8007019c2da87730022019435f807d00ae092479c873f22c6021426486cd1366009431486950d42000c19e86ef15820b4401b40038a96059495e8b8b077e2d4c5d3825700050096124935b05a214dc0128deb0e7e109a033c6bf00ca004402b87730b6a01f4124916300ce01c43668c7a80e3019400886bf00ae1dcc2da807d0492019c79c83e70bb617744d9806926b60b446f585371cb6106a034c6bf0c5e1a5483a805116e5019e096862f1021015e2da8773032a0fbc3c48725224500de55c8a20802316d40088d6b25ba019403c801106fe4b746fe40118ee616d435f807d006e01fc2658c7b0d9a26cc033801100ae0cf4510838f00d21cec32c86490e09015e0338c7b13661afc23b826d0fee197c382401180ca00443b985b50d7e01f4018c4470f321b2456d8b3b045a2e7a008c6bf0b6a1dcc01b807f00fa31ec26586cd00ce26cc2648011067a00c43828b031bd500c62da809520ea12ac2da87730d7e01f401b807f0992132c63d86cd1366019c008833d221d004604a80810b6a1afc01b807f0ee601f463d84cb0d9a0194038808d0782164426b907501324b141f48547068a00c42318057009a024425491030022032404b809d011e402c04d8f6c813b410c7b9809b89360a0c4c3408f81e2061c8fb87cd011e3f4c7e38f650506244a04bd00f20a2)))) (q (q (ReplayFast.packedGroup 6 0x182c211404f802e02e4052804e8173090c1f680a516aa1cfc16583e10e6e2d7421c806787c21cdc3968b3d27e604a200bc3ed014a1b14068863316ba005c014806715ae1cb43b084391afa1c2c16583e080cf005c05286c507f900a60528b5504d202945aa8267014a1b143198b5d0eea2d54002873f27ee0cf43b08e5b08da2efc0838223053e22442c740178d8a0294068801716ba18cc1f6877516aa116c033802921a6437409488d9202e041c7798e5b271900a6134829f0051019e05280d116ba019c23f8c4680cf02940688b5d08b61b1400b863307da02e43b188d9202e06440339114817302940688b5d08b6032c05c932d092102e60688465096a1b14052801718f62d549fb88d901a602e403840d383321bb2065c0a516ba116c23284b50d8a005c31983ed0eea2d5439f90d321ba159c59788d9202e02e4083873b0eca032c1c940a381462e92068c0d1014a1b1477540d18c1202943628dea8007000c2f48c7a81970eec03840a5800a32ba04dc09b1aa1028e05180a481730fb43ba93e1000a1712057d1e50d4e002a054d30f0b162e4a03ec793187901ae0028e9480b3071401f876b0f3e1e4c3b38e9f263a001465d859b00b24c6471b80ca80b315c4005404381a6010a01ec0d30f6d00a63048699093e47c47088e9e801700a4005802d8b164ffa014c00b198a2904005c00b08724a64014803d005a01641db8a2514e22eac0df4059805a002c01e843925320cd43a1803f076e051c09f87b10522016410f402d801600b4014843925320cd41db814725d2187c8aa8af2807b00a421c9299066a02bc0a991690f5d00b621c802d005210e494c9155144900b6245848904ca07b2014cdcf07d610e426784390052007c6e783eb076e25bc3f7913700d611d2005c743007a11140108335004e00b4220807d001614d4015844310a6123c05f80af15861d7401f83b7134202a43568099085101f601e8445088600840158027005a0cd43a1803f076e02e4561853510a61d7424780bf22aa02bc3ed89a101521ab404c862d079500f61db803c80972aa4375403da53200f44b680af017e122c244807d01a205ec02581ec81a30cd43a18dc301a20e5203ec0bf239e28ea01ec3350e8600fc3d889a1007a038c88686551d221a440f3807d0831038e071926f066a1ab424580990aad038e94c83350e864dbc24685610ab2107a01eca93007e26843d89299066a1d0c35786b10c12396c32a80990fd23a441908a7104ba00f418840a98eba1944357405788a608c401780a90e2e1c643119307114900be01783a70756038c02b89b081c7015c54940bd817a385c2bb8b63040101f60aa913680f3016c1f889e504724dfa02dc3f1047e3b2202bc0570b1201e202bc05b165a00bc1d583a700b631b464680e300b601f402b802f07560e9c65c86871426331a071c57500f3016c98e4063891e3acc46f80bf228d016e02b858b1d3a0e7c2c58891005e0e9c1ff857b0b1600bc1d3917f005e162c2c283a7169e00bc2c5858d27fe19cc42d901880af00bc1d583a700b60e7c35e806316ce2244350805680c7018c038c0052639018e35e839f11221a8453d855d0b1a0f2a017c07100c60ecc017803f13162f2a038c58d005e00fc0388be4805f00bc03c879300c501e62c58078805f01e401f807b0b1600ba03cc0e901c601e4249803f073e307c44880e5007e038c074858517ea0e7c03c8c1f1122305c609857b08a208845fe40e981c601e4249803f073e16143cb8c0b17262244604874f01d2301c2bd845104f22fda074c39f1122039635e86a114f60ff2071c0630f2601ec0314079807e1e847a6405b80f2038c1d183ad00b5038e1a4858b0089037e3cb8c128167328c2c580a10f2e0aaa050cca502fe35a405080b319d50336136800081434c8c05087590af6161469680df26961a6c004898f1ab6033465240df9ace162c07140a19abe037c6ad857b1a8a16143aa8ac7014234b206fc49301be359c35e86a10af60ff2071c7a11ab1037e3d18ca48167161c05940cd971a4c94563858d19d611440668c05269615ec6af84111a890336563868704624d946b240b38f4a3562036cfdf06fa0b04839405d82d602cc03680e520be039c857896d1fde406c066832918321f34403805d2176057c8188cff187503462b286d0819b42bc7f782bb05863d6c598907c8167034486580730092406c8b290c30042007c4b68fef02be05c4818905f0652033424487d90166431c8c8904c819b03342a885f305390346039802103c102ce06984f321863fbc28085090a0e431c86690cb147a10cc068893d0f8e215c43184c125460ae41ee83c12176462c0598369271a000206ec53d14a503662298dd325ad00e6085803881ab4d9c94e40af83ee16ba008c011015d034e069879f01a9035e1bd934e81ab034c3c9895a81a7034c4ab879912f9034e2c583cd129e1e644b940cf866e04c2065c1c5007e1dac389870f1e5d032651482e6817735c412b8c0a817345ac3d8409f992e268404f40b78ea6085c6aa40b58eaa1d5c53340b380be4e62029c053174102a6118845306a220fc420885f0ce1029e12b83a3000102966a88c171a762b8c29283a30ff9028e50b810f1a75005600a8a048143114413c409d9692043c4dc409b8f32325204cc3f104820d7a04bc25717d1) (q (ReplayFast.packedGroup 6 0x2d4a08ac003022904d60018aac8267000c684413180060b5a097c00316ad04b6001868c8257000c4b241298006067a093c0031a4d049600189268247000c61a40f5800631f2076c003163103260018cce8173000c62e4083800635fa03ec003175d01ee00189e280d7000c555406780062a3202cc00315650146336802c809b1b0c22e8050807327ec4fa40038ece4c740358ad500f6000c01c804d02ca071402c88e9116e019c04184c480cf01f409280670d820e9203ec16500b223a445b804d00722f4c03e4067824a019c3988acd0071019e0b28067007203242be931e80cf00e400180b9098a048c0338039000602e4262805911d222dc0e2900108963c4495d82310f3e2a2205cc05911d222dc0e2804d0072020e1158625089e01f62c1802c80cf01340e2805911d222dc3128039089e00b42be8f19128900e60b28e950ece4c040e2805911d222dc01c822b0c1a01363cf8003123900e602c88e9111e262c01680390106018201cc125000613141fa80f4800704940b281c500ce0d2401c877507da0cf403e8e9501da000c05c804c80fb04942df8039916204ac3c98039024a01f42da87730d8e0aec3cf90f5019501f60b2805911d2223c4c5802d20321d2c033883b116e239c0e2832f2542042c03e86031e221e7c3d5844b0a46495c054407d82ca0164474898b005a223c80c87670f3e02a42bf89548073019c0b2805911d2228c426883b11ce0da426b812500c201f401c8129024e14a430186050f261e7c50e817d225e343494f85990b9e0bec20784c10bae2162094c07d02521e4c033816500b223a441d856f251608c455e412b8f3e03f2094c16500b223a441d806700fa4a2c118888f131600b4030899915e901f603e879d0afe35d203ec16500b223a4447898b005a01844cc807c810726649864067a5da04940b286c7010622cc0338974810705940e2805911d222dc09292ed07e22f0c1158f190192463c085808300b223a444786c708b2018489f8d3c824f1d2c5b2412582ca016447488b7038a1e7c3c98b1b19923c6c547411fa7a626aa08ec44d0059046e2de80d31d3d045e42783c882271afc065410da3c6018207ac6c101e90426003931c820f430485f859320950416119835481ff42e4858842b20c103f68bf858b01f900e694592a1045600e207ecd19193103260058164801b003406440fb801a0d1a07cc00d050103de006867881eb003426640f3801a0a42078c00d127103be006835681db003412c40eb801a158a074c00d1fe9039e00681c681cb003484e40e3801a23ba069c00d1a3903460068ac2819700343c440838b02020a061c00d02a101363b38d53009a3952060c5b500c102e63608ea68167003433540a58d96199c55140a1801a225204ec51300590186030817f016500ce12b803280ef114401640618f320282003c007001b3224006877d0e122ac439f873d094a19343564047813a2fca020c799015100c669a810f141d00360068031019600b439f873d054a01043478a36801b032c5c7800d0cc201840658b8f0e421c7403b80471b0a375401090f080ef00340658b8f1d65003603080cb171e1cfc39e800d0d5a09dc6ea80e700df01cc010848c801b032c39f800d0e7a1ac402093030e7e1d0c12480610e7a0342006c06101961cfc390871d0e7a1d0c332800d1baa0a9434780410492181c6d9400d81ce01cc010800c80c32e3c06587d90efe1df403080a50dc501860308047171e032c3ec80310e7e1cf43a0846f0b1e17bc03782a500822c2a037cf5100ee3d22030c047171e032c3ec873f0e7a1d0426b846f00c201041528f5109b23d22030c741171e032c39e802d008e018439f84d708de163c3a182490172021c10986071246131406180c0808f2e3c065877f0e7e1cf43a0877d0e861ac4020824925861b8c237804700de084a061c781040605b460040478062032c0168b8f0e7e1cf43a08b1f16562c945938047164100c639f87430576092401840a5a81a139a018c0310576032c3bf873f0f021cf43a080a501a6039c5f1896d018637fc346893f0989034e15d803101721cfc39e874301a301bc6d940b9819600b45c7877f0e7e1d043be92c3092e03446ff40a5819600b405c8e0912da3754a0680a48173032c016873f0e7a1d0c34786071bda25b462d40318e7e0aec043874301a602e401840d381961cf43a0877f0e7e1e043a1913902da075c069846f098a181c3468eca81a7032c5c7877f0efa1b8a068c6e308dd01ee3c9807a819716249e340c38efe1df457540c19e5a126c6e040b98e7a1d0c2a540a5892e3d22018c0311d85020e2be931c80db05ac0b8896d085900b60168a9680530294014405d82ea0172033c5bb1e39018e7ef806d03b63f92027caef045e3632014cb55048205845e28632804f001498e80098d42353c350857b00121634031401d842a2b4a00dc02f2812011200bc73f000a02945aa83ed002e006c027801d004e1cdc1a288d90051009e1f680050a0e18d200ec73f000a02945aa83ed00362d5400e82688037020c00d802726c2019c06080c30bd5013e00b804f07da029400286c50a0e17ac31a80c10e5a1cdc1a288d916ba2b5c1fe404f800a222200bc0a516aa1cfc362804f067a005c3ba93f70286182430585790845013e00b80a50d8a013c96e85792766) (ReplayFast.packedGroup 6 0x224c42f886110d218840168275071900962c68002803f000c2c6801080270c3c18682988017002c1de80028017000c4b6800b07e6004c090816303ee02f40e6400b800616144b6800b0022105c012803503ee01cc257801f0092016c1b383630f0a1e1c39b84f10c6e05c40209407236a099c15b804b047a0e7401780628097047c1668b5901fe288a020c003006a01cc02481710b1625b4008800b082e01042034035800615ec00180250b1600d2020c011001608f4419802f00d900d600180bf0286123a012c00302d64d4c0018a7b06c607dc3b880bf0eb2123a011c58b0005004600183bd0006009453d8003066e0fac1af913700aa009400580cf1b9e00d43ac848f091a187c75980bf018a4cb401583e103ee008c48a898905a2325c04f870b01320b541cc806504c644d41b58010806b1dd406880f901de35f4062884515f5009600183eb066e1dd4005876f0eda0d7c89b80550af60464079821907c10046017800b0049003e80e87970f3232a45ea808d1505003601389ea80074c742bf8002800b14943a887aa80073a7c008800f001a4c6498e93010f3200d40028c1d112e2c5442180411b16000c078813300fa0412020d31d000a2c5447e804a8023003c00680a901924bc40088123116204bc98e85250ea2001458a8035111a490c301924e806b22c4894812e802302a400188b101fa1494076800d25e2003c98e8005162a03c411981291aee01642a2400fa6024c740028b150b1201da006c00d0006024498e93010022362c927800f027604fc1b6400fa63a001458a8603001e04ac458812f0a4a012c1f886c1097200d40588855078e23ec449929b028e21ac4fc87f0806b12e498e8005162a114c458812f0a4a1b043bc85bd202605f408d881f0f160362008c091001a4c04007812b263a22c409780030192048c9278751000a2c54360801101620f1c09d4011827e1744035400fa63a001458a88b1025e14940018925081604ec8ba924f2026180c00780c902461d442e8817d223a3a141db88c8801f45d409d8d8b02fa12ec0ba8e84801b0034007813300961e6498e830d000a0d2c58a804f1b16493c41180a507b5003e0ab806701da0034117800f0246493c0088087263a1afc87b90fd089612cc07b8e8e802303b4033822f01520034007812305420b1c41388251116217470f8e8f1e2e04e44768076801f0ec4006c04b001a00d40388b150082020c07a80ed00f6114c045822f116204bc3a88525016e00441f58337249e04c4301929d021622d400791370f56092c89180d712320d9472288c91fba0dcc7db40b7845e022c091924f05420352041c799006b0034025916713b600d4045927701920c343d28083000a2c5402781350d0a35cc41387151b7d00360258f4707e602dc00680350192459c93b80b9061a01c458a804f057a493a006c07126022c547a3810707e602dc1b488cf02661e64095800d0246114c9278331022d041e3cc896f119102de3ba8f3901e10246017804a8053041c0a6843c802f1dd43d8812d012200fc11e84b680073a7c001931d027e034a001c0b702f2493c74f8003002e2c541f6877500523d7414d81090256046e3018f13263a22c446885a5024e21f2014c0b702f2005c58a924f023600a409281091162049c980812b114a44f486b40299d3e0fb43ba8028824b04a43cc8158816f3a7c00183ed07ca0a6c1f1832b238a005c58a924f0c061dd498e88b10212169405b8127025612e466640298b4a4c7200bc017024a4c6474f86c50051005e1a480171d3d056603e927681af0fac06b80ce82af055c98e41438d3627aa078c0f1263904966e7812481e32c540788e9e8237046c98e4061828605040304157800a2c520aac077122d01f603e810f13b5054e3cc80fc82a30544028814914c905465338147182100b624e802c829b125c016414b893600b20a4c67b0059051e343802c828b145c01640618b5601820a1c19500c105062db8060827f16c4030413b8ee6018209bc02f03b104b601787b0806f00bc01b411f805e2f1a00ac0152039028e3cb80a2822b297c1d08a4481ef37d44a940eb950e2d846598c2f03b232f2071c4a71c8103763d280fc818f03ec2454075846606bc082844b107e1a2442f81cf010e3c641648667120901ae29386030c3a165433386cb27ad016631188970e2e4232006c22f0095001e288802c80074c742c4800300b205741f686c101c61dd42d280f7000e0014096806b0e1201d439c872d066e003203ac775222a14c407586ac80d7000c0ae86670d82001458a829b249e4ce4453405980061b041f680050eea169400380c5026e0a6c9278b150e1a1c2433386cb0de6229c34e812c80071b041f680f700c21dd42d280e3000e001408f8003018a104c0f381e303d601642a583bf00d6031c083807525fe0e440bb40c78b1204b2035c6c107da03dc0038c3880b3000c209831d00462ee2001c31d0d820fb407b80e308364fdc06380590d820fb407b806101c6001c0028b150eea16940358003263101ae0028b150cce1c1436586e9027209dc2b8866f022901661f68bc3231e17340d84003a49e04ec001823100d6016406e82928277493c8099301135a04aa08fd31d235e17ec06940918eea02443d840038006047a027c003009d037600180dc816f000c05b41398006))) (q (ReplayFast.packedGroup 6 0x3e433a8e4109e6012419e81010716000402f801f0d561bd40058703002a12c417c802104ea3dec7c9865b01b6022c01e4021906e0094004803f059a431400e400b8012009441b803f00162a4438482730d820b34016401f80120cf401080bf106e009401380ad009a490425880ab003d00a60048025003600fc3d88029091e00248aa808280530024012801b007e1ec403d802880370094004807b00361dd4014c33d01f1006e004815f00f6006c1cb87330105006e0129155091d0056004803f0f6201ec07c833d1c821f641d7811101822fe4014400d801a0094005890d091900260128017010e00242b08014802f008c4f54015891a123c01580c5029d004e0a080808023021c4f54009802601e400d80110026021c00a80230012010441b8b931162002c80e8031002e00cc04e8d0b18ea2fa40178d0e8067302c6568d6d005e3522018c00b008a0c84124818f006241cc04a8cac802f170c1fa8a4f0d8e005c0654031801601141908249031e28b4839400995061e64004402f80ee47a430840118f4a004200dc07100d5004600888370151004600980870046006c13f8025002222c407e80870cce01cc3d08cb700ee08c401a401b806e004e01280232816008c0188013004e002c00d890d0075006e01180310026009c00d883708dd006e0118015005e00c4009801b04da09cc130807d0e06040c000801700664bbc0408039007722c42464039828239046fe800b01f603440248275087a0f7c04740339c8237f400580c700c203949a0818d0051004e00d8013019900c60118033007200c41424033802a170c26b8023005e006c00b800b0dea009c35f81130102030c124826d00664bbc04940338002105c00b801504e608f4855907905e623c47f480e7006500e60468031802a00bc1368030806707240bb40318b86005c0748321192e09cc35580890c5e322a00dc00b003500be01288b100de02fc2474013805e00c40098145012e3442018c3991a36095c5f6402f800e027405d8398803f002c048801f00c62c8c0a28b28802b20dc00a8041002a009c0199321001622c40118031005e09b40008053017600e40b581710096043c80181f101fa23e45ee40399162008c012803b007205da01dc00b007500ce4588015004a002c02080330077236c2464033802a00c40178023004a00cc02088b1028a00e40bb80e3091e3acc004932d143d00e636e848e80670054020803100460094017800b04da00040a2901d1726043c4c64031802a009c14540158046002c00a802f008a015404c8025116201dc03291290a4a223444c8b850732021c00e80b50aa900560118031004a22c400a940b008e2e4c01c88f9013600cc0a4803b1a9900ce07e80330135011ea05800b2642054480e803b0141005601280310046002c1368001002a4c84023810f036d011e4ca898c802b0004458800b00fe0054990804702a201dc02e90c31276098203fc00b0cce00549908047203a01dc087807f131a26d44e0889b0ea22bfa00ac25701460052018c08700f2008c035866700e222c4018827f0072027c99080a18142301c47c8d468143037c47c80dc813f00ec99040398016407201bc00b010e2eb2018c023010e09fc011808700f201ac038800b172a008c01c8037028a00c201cc0231162027c9908077021e00e44f089bd112e210c308409f828a2e4c08788f680ab01540544099805e2a1452583a114c9007e0058091000e027400f808b195a0e6418690ac812737f446184e6812300bc046804480cb019407e408d828a0e62045c11d1725022635f86c30d55000e6a78002810f22440014083827a000a040c619000501f63b6800280f71d7400140798eb2000a039c697000501c634f800280db1a6c001406b8ee2000a033c3bb00050196017803f02290156017803f00a90076011801c80b7161c00140598f4a002600189eb001235bc02c814715a5016600185850006013c80e831713d600246b78b9300ee01645698231010a282c0508d130c1a22f445f887510860d3438c854080b327ac027901d1aea2b4c00180091ade04dc6bc405581262972027c003077a002a025c9bd014e2852024d07b029a3e0201dc02f00ee020201bc03b172500d668a9128805b092483d905d1242430200fc007013a2cd2009c145013a2a92008cf4f0005002e0018023003e00440058797005e0852008c00b005e008ca02400b8006163400180350eb2002c32a87708017000c458803511220044009800b000200b485c804901c200da016c011002600b2024c00311220e64009800b1f22052c85d8361188e490442540358006004c008800b1f2215ec30f814d217100460088416805b002c0a68f908027000c0098023003f02bc4f54013800600b47088003005a002400993f5064201e421c89968027007c11e802d0092012c009803504da00bc000827304f618bc0a690ac806b00bc01a404b8006002401781b50d4a3e3c1908035806a325a024c0030b1a002a020ce11000500d61288089257a09ac3c2863c802700b40098997036a0264718846b0069004e001802d0012007c11e802f06420e740098f8a806b000c0168009003e008c01a8234805b000c00f8023005a0ed444889ea806b001c0a28402805b000c2bd8003004a007c1e1823d0b0a09f43aa8601028e2bf403b85250a82) (q (ReplayFast.packedGroup 4 0x278405980151865000e00c8005001e006400080070166000c0a380208007000c6614005801e330c00680038f2e016c6544001800e00640009345106e005c054801d15122614301810f000a439419780030b7629b40698a228003001c00c93450166000400e8a89120629b4301832f000a042c00f8e231445001641b80a9001622c400240118dea005a003c0250046001a006c837015201dc0079345150e27740a3801a800f006400b800d000e21ca006c837015201dc0079345195231d40368cab001a004436089d90e0a2a0c00986cb028e1efa008c8370152043c02b8a82801b20dc6558001129a02a49a28b1104660034008856d0216007c4ec810d1ae9006665d80231b31003e007802700463a72007c02b001200640078be10f4a008c034400f8c76008c007400581fa001441c4019804a4d1401680191162054a00cc07700a2180400e8231003100b69a2832d02a9009e0138016802704ec009402b906e4c82014c023203a00943cc8bb114b22f6c0a381368033083400c4003800601d2010c00301d5007e00180428037000c042401980061c6a00ac0030705004600182ac801b000c4f6400b80060d3a000c17300010026033800080070e7c000c023002222c400480250036000c01f87b1001a20dc03d802902b6123c00c8361091a) (ReplayFast.packedGroup 2 0x12804f004e008c000879900b1000641b9345015200640038011000208c40018005002e00240128077028e006c4ef8603026e3a3c2b689c3116a030442e80d315921032004c025106e001c00c80b3268a000411880a900ee051c00a8c3718624efc0048028800b20dc11880a90cce01b403880770036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43333 : (runProg 6 (evenMask 217) (s43333,get4 s43333 0) p43333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h15 h40 h64 h76 h84 h87 h96 h99 h104 h108 h117 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s43333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,Z7069,(R u1 Z3 1)⟩,⟨(R u76 Z795 76),(R Z5035 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1558,Z5483,Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z6078,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3689,Z7531,(R u71 (R u65 Z231 65) 71)⟩,⟨Z979,(R (R Z5119 u84 84) u96 96),Z979,Z979⟩,⟨(R u99 Z1799 99),(R Z5608 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2679,Z6252,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z427 65),(R Z4131 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5222 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5705,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2911,Z6462,Z2911,Z2911⟩⟩,⟨⟨(R Z620 u15 15),(R Z4904 u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1374,Z5383,Z1374,Z1374⟩,⟨(R u108 Z2282 108),Z5854,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3206 126),Z6796,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3522,Z7192,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5056 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1612,(R Z5508 u127 127),Z1612,Z1612⟩,⟨(R Z2584 u58 58),Z6118,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z291,Z3733,Z7641,Z291⟩,⟨Z1032,(R Z5138 u84 84),Z1032,Z1032⟩,⟨(R u99 Z1847 99),(R Z5629 u96 96),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2703,Z6310,Z2703,Z2703⟩⟩,⟨⟨(R u76 Z478 76),(R Z4264 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5259,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u40 Z2056 40),(R (R Z5749 u117 117) u127 127),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2951 121),Z6536,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z650,(R Z4936 u127 127),Z650,Z650⟩,⟨Z1395,Z5409,Z1395,Z1395⟩,⟨Z2334,Z5956,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6887,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z7299,(R u1 Z43 1)⟩,⟨Z908,(R Z5077 u84 84),Z908,Z908⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5558 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2635,Z6168,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3784,Z7745,(R u71 Z324 71)⟩,⟨Z1082,(R (R Z5168 u84 84) u117 117),Z1082,Z1082⟩,⟨Z1894,(R Z5645 u96 96),Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6360,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4396,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5788 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6606,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z687,(R Z4965 u127 127),Z687,Z687⟩,⟨Z1447,Z5426,Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z5990,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7453,Z141⟩,⟨Z942,(R Z5094 u84 84),Z942,Z942⟩,⟨Z1750,(R Z5588 u96 96),Z1750,Z1750⟩,⟨(R u99 Z2658 99),Z6202,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z362 71),Z3837,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,(R Z5185 u84 84),Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z5672,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2848,Z6408,Z2848,Z2848⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4524,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1337,(R Z5347 u96 96),Z1337,Z1337⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5832 u117 117),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4988 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1495,(R (R Z5442 u96 96) u127 127),Z1495,Z1495⟩,⟨Z2440,Z6034,Z2440,Z2440⟩,⟨Z3415,Z6974,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3473,Z7080,(R u1 Z7 1)⟩,⟨(R Z808 u96 96),Z5040,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1568,Z5489,Z1568,Z1568⟩,⟨(R u121 Z2535 121),Z6094,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z259,Z3694,Z7568,Z259⟩,⟨Z983,(R (R (R Z5123 u84 84) u96 96) u117 117),Z983,Z983⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5613 u96 96) u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2683,Z6264,Z2683,Z2683⟩⟩,⟨⟨Z436,(R Z4172 u84 84),Z436,Z436⟩,⟨Z1187,(R Z5235 u96 96),Z1187,Z1187⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5716 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6486,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4910 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1379,Z5394,Z1379,Z1379⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5860,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6816,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7213,(R u65 Z31 65)⟩,⟨Z859,(R Z5064 u84 84),Z859,Z859⟩,⟨(R u64 Z1616 64),(R Z5513 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2590,Z6126,Z2590,Z2590⟩⟩,⟨⟨Z295,Z3739,Z7665,Z295⟩,⟨Z1046,(R Z5145 u84 84),Z1046,Z1046⟩,⟨(R u99 Z1854 99),(R Z5633 u96 96),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2714 u84 84),Z6318,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z483,Z4313,Z483,Z483⟩,⟨(R (R Z1234 u84 84) u96 96),Z5265,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z5765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6558,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R Z4948 u117 117),Z654,Z654⟩,⟨Z1401,(R (R Z5414 u117 117) u127 127),Z1401,Z1401⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7322,(R u65 Z63 65)⟩,⟨(R Z912 u84 84),(R Z5081 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1704 65),Z5563,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6176,Z2643,Z2643⟩⟩,⟨⟨Z334,Z3801,Z7758,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5172 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1899,Z1899⟩,⟨(R Z2821 u117 117),Z6368,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z531,Z4416,Z531,Z531⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨(R u108 Z2164 108),Z5799,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3020 57),Z6622,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z695,Z4973,Z695,Z695⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z5998,Z2402,Z2402⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3641,Z7492,(R Z165 u12 12)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5100 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1755,(R Z5593 u96 96),Z1755,Z1755⟩,⟨Z2667,Z6224,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z368 71),Z3859,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1125,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1125,Z1125⟩,⟨(R Z1972 u104 104),(R Z5683 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2857,Z6418,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z586 76),Z4624,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R (R Z5351 u96 96) u127 127),Z1341,Z1341⟩,⟨(R u99 Z2233 99),(R Z5837 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 Z3089 64),Z6732,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4998 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1499,Z5457,Z1499,Z1499⟩,⟨(R Z2451 u127 127),Z6042,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,Z6992,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7097,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5045,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1579 u15 15),Z5494,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2548 121),Z6102,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3710,Z7589,Z270⟩,⟨Z987,(R Z5127 u84 84),Z987,Z987⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5618 u96 96),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2689,Z6292,Z2689,Z2689⟩⟩,⟨⟨(R Z461 u12 12),(R Z4184 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1197,(R Z5240 u96 96),Z1197,Z1197⟩,⟨(R u40 Z2041 40),Z5733,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2940 57),Z6496,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z631,(R Z4918 u84 84),Z631,Z631⟩,⟨Z1387,Z5398,Z1387,Z1387⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3231,Z6839,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7255,Z35⟩,⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨Z1659,(R (R Z5517 u96 96) u117 117),Z1659,Z1659⟩,⟨Z2607,Z6136,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z305 7),Z3757,Z7697,(R u7 Z305 7)⟩,⟨(R Z1070 u87 87),(R Z5151 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z1864 108),(R (R Z5637 u96 96) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2718 u84 84),Z6342,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z493,Z4328,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5288 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6566,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4953 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1409,(R Z5418 u96 96),Z1409,Z1409⟩,⟨(R u126 Z2377 126),Z5972,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7409,(R u65 Z67 65)⟩,⟨Z917,(R Z5085 u84 84),Z917,Z917⟩,⟨Z1726,(R Z5577 u117 117),Z1726,Z1726⟩,⟨(R u99 Z2647 99),Z6184,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3808,Z7817,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1107,(R Z5176 u84 84),Z1107,Z1107⟩,⟨(R Z1920 u117 117),Z5654,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2828,Z6390,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z573 76),(R Z4448 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1312 u58 58),(R Z5339 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,(R Z5810 u127 127),Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z6666,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z701,(R Z4980 u96 96),Z701,Z701⟩,⟨Z1475,(R Z5434 u96 96),Z1475,Z1475⟩,⟨Z2413,Z6018,Z2413,Z2413⟩,⟨Z3380,Z6944,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3665,Z7510,(R u76 Z185 76)⟩,⟨Z971,(R Z5110 u84 84),Z971,Z971⟩,⟨Z1760,(R Z5598 u96 96),Z1760,Z1760⟩,⟨Z2671,Z6232,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5195 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u104 104),Z5693,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6440,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4668,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨(R u108 Z2273 108),Z5844,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3119 u128 128),Z6764,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z774,Z5010,Z774,Z774⟩,⟨(R u126 Z1544 126),(R Z5463 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6050,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3443,Z7001,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7134,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5051 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5503 u117 117),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2564,Z6110,Z2564,Z2564⟩⟩,⟨⟨Z287,Z3716,Z7596,Z287⟩,⟨Z992,(R Z5133 u84 84),Z992,Z992⟩,⟨Z1834,(R Z5623 u96 96),Z1834,Z1834⟩,⟨Z2695,Z6300,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z469 76),Z4224,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1206,(R Z5245 u96 96),Z1206,Z1206⟩,⟨(R u40 Z2052 40),(R Z5742 u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2947 57),Z6524,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4924 u96 96),Z644,Z644⟩,⟨Z1391,(R Z5402 u127 127),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5870 u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6846,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,Z7293,(R u1 Z39 1)⟩,⟨Z895,(R (R Z5072 u84 84) u127 127),Z895,Z895⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5524,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2612,Z6158,Z2612,Z2612⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3778,Z7733,(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5159 u84 84),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1879,(R Z5641 u96 96),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6350,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4371 u96 96),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u121 Z1270 121),Z5301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5778 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨Z1424,Z5422,Z1424,Z1424⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,Z7442,(R u65 Z71 65)⟩,⟨Z935,(R (R Z5089 u84 84) u96 96),Z935,Z935⟩,⟨Z1739,(R (R Z5583 u117 117) u127 127),Z1739,Z1739⟩,⟨Z2652,Z6194,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3825,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,(R Z5181 u84 84),Z1113,Z1113⟩,⟨(R u40 Z1925 40),Z5661,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2836,Z6398,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z578 76),(R Z4464 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1322,(R Z5343 u96 96),Z1322,Z1322⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5822 u127 127),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R u121 Z3046 121),Z6704,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4984 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,(R Z5438 u96 96),Z1484,Z1484⟩,⟨Z2428,Z6026,Z2428,Z2428⟩,⟨Z3386,Z6957,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3674,Z7522,(R u7 (R u1 Z205 1) 7)⟩,⟨Z975,(R (R Z5115 u84 84) u96 96),Z975,Z975⟩,⟨Z1764,(R Z5603 u96 96),Z1764,Z1764⟩,⟨Z2675,Z6240,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z418 65),Z4059,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z5207 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5697 u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2885,Z6452,Z2885,Z2885⟩⟩,⟨⟨Z599,(R Z4716 u117 117),Z599,Z599⟩,⟨Z1368,Z5376,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5849 u117 117) u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3198 126),Z6782,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5020 u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1553,(R Z5477 u117 117),Z1553,Z1553⟩,⟨(R u108 Z2487 108),Z6062,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3451,Z7058,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,Z7072,(R u1 Z4 1)⟩,⟨(R u76 Z797 76),Z5036,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1560,(R Z5484 u117 117),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6080,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3690,Z7540,(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R (R Z5120 u84 84) u96 96),Z980,Z980⟩,⟨(R u99 Z1803 99),(R Z5610 u96 96),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2680,Z6254,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4137 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5224,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5706 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2917,Z6464,Z2917,Z2917⟩⟩,⟨⟨(R Z621 u15 15),(R Z4905 u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1375,(R Z5386 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5855,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3207 126),Z6804,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z7202,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5060 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1613 64),(R Z5510 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3735,Z7650,Z292⟩,⟨Z1034,(R Z5140 u84 84),Z1034,Z1034⟩,⟨(R u99 Z1848 99),(R Z5630 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2704,Z6312,Z2704,Z2704⟩⟩,⟨⟨(R u76 Z479 76),Z4291,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5261,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2083,(R Z5751 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6538,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z651,(R Z4939 u96 96),Z651,Z651⟩,⟨Z1396,Z5410,Z1396,Z1396⟩,⟨Z2336,Z5958,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6888,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,Z7307,(R u1 Z44 1)⟩,⟨Z909,(R Z5078 u84 84),Z909,Z909⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5559,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2637 u35 35),Z6170,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 Z326 71),Z3789,Z7746,(R u71 Z326 71)⟩,⟨Z1088,(R Z5169 u84 84),Z1088,Z1088⟩,⟨Z1895,(R (R Z5646 u96 96) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6362,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4405 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1279 121),(R Z5312 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5794,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6608,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z689,(R Z4966 u96 96),Z689,Z689⟩,⟨Z1458,(R Z5427 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2394 126),Z5992,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3620,Z7488,(R Z162 u12 12)⟩,⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨Z1751,(R Z5589 u96 96),Z1751,Z1751⟩,⟨(R u99 Z2659 99),Z6210,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,(R (R Z5186 u84 84) u127 127),Z1121,Z1121⟩,⟨Z1957,Z5673,Z1957,Z1957⟩,⟨Z2849,Z6410,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z583 76),Z4528,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1338,(R (R Z5348 u96 96) u117 117),Z1338,Z1338⟩,⟨(R u99 Z2226 99),(R Z5833 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 Z3060 121),Z6716,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4989 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1496,Z5447,Z1496,Z1496⟩,⟨(R Z2448 u127 127),Z6036,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3422,Z6980,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,Z7082,(R u1 Z10 1)⟩,⟨Z811,(R Z5041 u127 127),Z811,Z811⟩,⟨(R Z1574 u15 15),Z5491,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2541 121),Z6096,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3696,Z7578,Z267⟩,⟨Z984,(R (R Z5124 u84 84) u96 96),Z984,Z984⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5614 u96 96),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2684,Z6272,Z2684,Z2684⟩⟩,⟨⟨Z440,(R (R Z4176 u84 84) u117 117),Z440,Z440⟩,⟨Z1191,(R Z5236 u96 96),Z1191,Z1191⟩,⟨(R u71 Z2023 71),Z5718,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6488,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z626,(R Z4911 u84 84),Z626,Z626⟩,⟨Z1381,Z5395,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5861 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 Z3219 64),Z6829,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7217,(R u65 Z32 65)⟩,⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1623,(R Z5514 u96 96),Z1623,Z1623⟩,⟨Z2596,Z6130,Z2596,Z2596⟩⟩,⟨⟨Z296,Z3750,Z7688,Z296⟩,⟨Z1047,(R Z5146 u84 84),Z1047,Z1047⟩,⟨(R u108 Z1858 108),(R (R Z5634 u96 96) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2715 u84 84),Z6326,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z485,Z4316,Z485,Z485⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z5766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6560,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4950,Z657,Z657⟩,⟨Z1403,Z5415,Z1403,Z1403⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7354,(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R Z5082 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1712,(R Z5565 u127 127),Z1712,Z1712⟩,⟨Z2644,Z6178,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z335 7),Z3803,Z7766,(R u7 Z335 7)⟩,⟨Z1103,(R Z5173 u84 84),Z1103,Z1103⟩,⟨Z1902,(R Z5650 u96 96),Z1902,Z1902⟩,⟨Z2825,Z6370,Z2825,Z2825⟩⟩,⟨⟨Z535,(R Z4420 u127 127),Z535,Z535⟩,⟨Z1302,Z5324,Z1302,Z1302⟩,⟨Z2171,(R Z5801 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6626,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,(R Z4975 u117 117),Z696,Z696⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5431 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6000,Z2404,Z2404⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3656,Z7499,(R Z166 u12 12)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5101 u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1757,(R Z5595 u96 96),Z1757,Z1757⟩,⟨Z2668,Z6226,Z2668,Z2668⟩⟩,⟨⟨(R Z386 u104 104),Z3861,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1126,(R Z5190 u84 84),Z1126,Z1126⟩,⟨(R Z1973 u104 104),(R Z5686 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6426,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4648 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1346,Z5353,Z1346,Z1346⟩,⟨(R u108 Z2269 108),(R Z5839 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6733,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z751 71),Z4999,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1533 126),Z5459,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2452 u127 127),Z6044,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3428,Z6993,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7119,(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R Z5046 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1591,(R Z5498 u127 127),Z1591,Z1591⟩,⟨(R Z2556 u117 117),Z6104,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z271,Z3712,Z7591,Z271⟩,⟨Z988,(R Z5128 u84 84),Z988,Z988⟩,⟨Z1818,(R Z5619 u96 96),Z1818,Z1818⟩,⟨Z2691,Z6294,Z2691,Z2691⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4187 u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1200,(R Z5241 u96 96),Z1200,Z1200⟩,⟨(R u40 Z2042 40),(R Z5737 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2941 57),Z6500,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z632,(R Z4919 u84 84),Z632,Z632⟩,⟨Z1388,(R Z5399 u117 117),Z1388,Z1388⟩,⟨Z2310,(R Z5867 u127 127),Z2310,Z2310⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6840,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,Z7263,(R u1 Z36 1)⟩,⟨Z882,(R (R Z5069 u84 84) u117 117),Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z5518 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6138,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z306 7),Z3763,Z7710,(R u7 Z306 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5155 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1871,(R Z5638 u96 96),Z1871,Z1871⟩,⟨Z2735,Z6344,Z2735,Z2735⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4340,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u57 Z1250 57),Z5292,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),(R Z5773 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),Z6568,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4955,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7413,(R u65 Z68 65)⟩,⟨Z919,(R Z5086 u84 84),Z919,Z919⟩,⟨Z1729,Z5578,Z1729,Z1729⟩,⟨Z2648,Z6186,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z339 7),Z3809,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R (R Z5177 u84 84) u127 127),Z1108,Z1108⟩,⟨(R Z1921 u117 117),Z5655,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2829,Z6392,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4456 u96 96) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5340 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2208,(R Z5815 u127 127),Z2208,Z2208⟩,⟨(R u57 Z3031 57),Z6668,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z702,(R Z4981 u96 96),Z702,Z702⟩,⟨Z1478,(R Z5435 u96 96),Z1478,Z1478⟩,⟨(R Z2423 u15 15),Z6020,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3382,Z6946,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3666,Z7512,(R (R Z190 u67 67) u84 84)⟩,⟨Z972,(R Z5112 u84 84),Z972,Z972⟩,⟨Z1761,(R Z5600 u96 96),Z1761,Z1761⟩,⟨Z2672,Z6234,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5198,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5694 u117 117),Z1977,Z1977⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6444,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4671 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1355,Z5371,Z1355,Z1355⟩,⟨(R u108 Z2274 108),(R Z5846 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6765,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5011 u127 127),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u126 Z1545 126),Z5467,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u40 Z2463 40),Z6052,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3445,Z7013,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7135,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5052 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5504 u117 117),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2576,Z6112,Z2576,Z2576⟩⟩,⟨⟨Z288,Z3718,Z7603,Z288⟩,⟨Z1023,(R Z5135 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1837 40),(R (R Z5624 u96 96) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2697,Z6302,Z2697,Z2697⟩⟩,⟨⟨Z472,Z4248,Z472,Z472⟩,⟨Z1207,(R (R Z5246 u96 96) u127 127),Z1207,Z1207⟩,⟨(R u40 Z2053 40),Z5744,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6528,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z646,Z4929,Z646,Z646⟩,⟨Z1392,Z5405,Z1392,Z1392⟩,⟨Z2326,(R (R Z5871 u117 117) u127 127),Z2326,Z2326⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6884,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7294,(R u1 Z40 1)⟩,⟨Z897,(R Z5073 u84 84),Z897,Z897⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6160,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3780,Z7739,(R u71 Z318 71)⟩,⟨Z1076,(R Z5163 u84 84),Z1076,Z1076⟩,⟨Z1885,(R (R Z5642 u96 96) u127 127),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6352,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z519 u15 15),Z4380,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5302 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z5782 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),Z6596,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z683,(R Z4962 u117 117),Z683,Z683⟩,⟨(R u76 Z1430 76),Z5423,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2388 126),Z5982,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,Z7444,(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z5091 u84 84),Z938,Z938⟩,⟨Z1741,(R Z5585 u127 127),Z1741,Z1741⟩,⟨(R u99 Z2655 99),Z6196,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3830,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1114,(R (R Z5182 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u40 Z1928 40),(R Z5662 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2837,Z6400,Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4467 u96 96) u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1328,(R Z5344 u96 96),Z1328,Z1328⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5827 u127 127),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u121 Z3047 121),Z6708,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4985 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,(R (R Z5439 u96 96) u117 117),Z1485,Z1485⟩,⟨Z2429,Z6028,Z2429,Z2429⟩,⟨Z3388,Z6961,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3675,Z7523,(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R (R Z5116 u84 84) u96 96),Z976,Z976⟩,⟨(R u99 Z1794 99),(R (R Z5604 u96 96) u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2676,Z6242,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z421 65),(R Z4107 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5699,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),Z6454,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z606,(R Z4727 u127 127),Z606,Z606⟩,⟨Z1369,(R Z5378 u117 117),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5850,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3199 126),Z6783,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z785 76),Z5026,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨(R u108 Z2493 108),Z6066,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,Z7073,(R u1 Z5 1)⟩,⟨Z799,Z5037,Z799,Z799⟩,⟨Z1564,(R Z5487 u127 127),Z1564,Z1564⟩,⟨(R u57 Z2515 57),Z6090,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3691,Z7554,(R u71 (R u65 Z233 65) 71)⟩,⟨Z981,(R (R Z5121 u84 84) u96 96),Z981,Z981⟩,⟨(R u99 Z1805 99),(R Z5611 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2681,Z6256,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4140 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5227,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z5707 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6472,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4908 u84 84) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1376,Z5388,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5858 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z3208 126),Z6807,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7205,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5061 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5511 u96 96),Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),Z6122,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3737,Z7652,Z293⟩,⟨Z1038,(R Z5141 u84 84),Z1038,Z1038⟩,⟨(R u108 (R u99 Z1852 99) 108),(R (R Z5631 u96 96) u127 127),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2706,Z6314,Z2706,Z2706⟩⟩,⟨⟨(R u76 Z480 76),(R Z4299 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5262,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),(R Z5752 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6546,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨Z1398,(R Z5411 u127 127),Z1398,Z1398⟩,⟨Z2339,Z5960,Z2339,Z2339⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6889,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7310,(R u1 Z45 1)⟩,⟨Z910,(R Z5079 u84 84),Z910,Z910⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5561,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2640,Z6172,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z331 71),Z3791,Z7747,(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,(R (R Z5647 u96 96) u117 117),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6364,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4407 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1280 121),(R Z5314 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5795 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,Z6618,Z3018,Z3018⟩⟩,⟨⟨Z692,Z4968,Z692,Z692⟩,⟨Z1461,Z5428,Z1461,Z1461⟩,⟨Z2396,Z5994,Z2396,Z2396⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,Z7490,(R Z163 u12 12)⟩,⟨Z958,(R Z5096 u84 84),Z958,Z958⟩,⟨Z1752,(R Z5591 u96 96),Z1752,Z1752⟩,⟨Z2661,Z6212,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1123,(R (R Z5187 u84 84) u117 117),Z1123,Z1123⟩,⟨Z1960,(R Z5679 u127 127),Z1960,Z1960⟩,⟨Z2850,Z6412,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z584 76),(R Z4575 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1339,(R Z5349 u96 96),Z1339,Z1339⟩,⟨(R u99 Z2230 99),(R (R Z5834 u117 117) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3069 u127 127),Z6717,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4990 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1497,(R Z5453 u127 127),Z1497,Z1497⟩,⟨Z2449,Z6038,Z2449,Z2449⟩,⟨Z3424,Z6982,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7085,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5043 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1577 u15 15),Z5492,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2542 121),Z6098,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3707,Z7586,Z268⟩,⟨Z985,(R (R Z5125 u84 84) u96 96),Z985,Z985⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5615 u96 96),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2685,Z6284,Z2685,Z2685⟩⟩,⟨⟨Z450,(R Z4177 u84 84),Z450,Z450⟩,⟨Z1193,(R Z5237 u96 96),Z1193,Z1193⟩,⟨(R u40 Z2031 40),(R Z5731 u127 127),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6490,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z628,(R Z4914 u84 84),Z628,Z628⟩,⟨Z1384,(R Z5396 u127 127),Z1384,Z1384⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5862 u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 Z3220 64),Z6831,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,Z7225,(R u65 Z33 65)⟩,⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨(R u64 Z1625 64),(R Z5515 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2599,Z6132,Z2599,Z2599⟩⟩,⟨⟨Z297,Z3754,Z7689,Z297⟩,⟨Z1049,(R (R Z5147 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u108 Z1859 108),(R Z5635 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2716 u84 84),Z6328,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z486,(R Z4319 u96 96),Z486,Z486⟩,⟨(R u57 Z1239 57),(R Z5267 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z5767 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6562,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,(R Z4951 u127 127),Z663,Z663⟩,⟨Z1405,(R Z5416 u127 127),Z1405,Z1405⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7360,(R u65 Z65 65)⟩,⟨(R Z914 u84 84),(R Z5083 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1723,(R Z5571 u127 127),Z1723,Z1723⟩,⟨(R u99 Z2645 99),Z6180,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z336 7),Z3805,Z7768,(R u7 Z336 7)⟩,⟨Z1104,(R (R Z5174 u84 84) u117 117),Z1104,Z1104⟩,⟨Z1908,(R (R Z5651 u96 96) u127 127),Z1908,Z1908⟩,⟨Z2826,Z6378,Z2826,Z2826⟩⟩,⟨⟨Z538,(R Z4441 u96 96),Z538,Z538⟩,⟨(R (R Z1310 u30 30) u58 58),Z5325,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z5806 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3022 57),Z6628,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z699,(R Z4978 u127 127),Z699,Z699⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5432 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨Z3376,Z6937,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3661,Z7502,(R u76 Z178 76)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5102 u84 84) u96 96),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1758,(R Z5596 u96 96),Z1758,Z1758⟩,⟨Z2669,Z6228,Z2669,Z2669⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨Z1127,(R (R Z5191 u84 84) u127 127),Z1127,Z1127⟩,⟨(R Z1974 u104 104),Z5691,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6428,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4651,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1347,Z5356,Z1347,Z1347⟩,⟨(R u108 Z2271 108),Z5840,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),Z6734,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z754,Z5000,Z754,Z754⟩,⟨(R u126 Z1535 126),Z5461,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2453 u127 127),Z6046,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3430,Z6995,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7126,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5499 u117 117),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2560,Z6106,Z2560,Z2560⟩⟩,⟨⟨Z273,Z3713,Z7594,Z273⟩,⟨Z989,(R Z5131 u84 84),Z989,Z989⟩,⟨(R u40 Z1830 40),(R Z5620 u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2693,Z6296,Z2693,Z2693⟩⟩,⟨⟨(R Z464 u12 12),(R Z4201 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1203,(R Z5242 u96 96),Z1203,Z1203⟩,⟨(R u40 Z2044 40),(R Z5739 u117 117),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2945 57),Z6504,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,(R (R Z4920 u84 84) u127 127),Z635,Z635⟩,⟨Z1389,Z5400,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6842,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,Z7270,(R u1 Z37 1)⟩,⟨Z885,(R Z5070 u84 84),Z885,Z885⟩,⟨(R u1 Z1668 1),(R Z5519 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6146,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z309 7),Z3775,Z7721,(R u7 Z309 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5156 u84 84) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1876,(R (R Z5639 u96 96) u117 117),Z1876,Z1876⟩,⟨(R (R Z2740 u54 54) u61 61),Z6346,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4356 u117 117),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u121 Z1265 121),Z5295,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z5776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4957,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1415 u12 12),Z5420,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7424,(R u65 Z69 65)⟩,⟨Z924,(R (R Z5087 u84 84) u127 127),Z924,Z924⟩,⟨Z1734,(R Z5580 u127 127),Z1734,Z1734⟩,⟨(R u99 Z2649 99),Z6188,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,(R Z5178 u84 84),Z1109,Z1109⟩,⟨(R Z1923 u117 117),Z5656,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2830,Z6394,Z2830,Z2830⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4459 u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5341 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5816 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z703,(R Z4982 u96 96),Z703,Z703⟩,⟨Z1479,(R Z5436 u96 96),Z1479,Z1479⟩,⟨(R Z2425 u15 15),Z6022,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3384,Z6949,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3670,Z7516,Z194⟩,⟨Z973,(R Z5113 u84 84),Z973,Z973⟩,⟨Z1762,(R Z5601 u96 96),Z1762,Z1762⟩,⟨Z2673,Z6236,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z5201,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5695,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2878,Z6446,Z2878,Z2878⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4672 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1358,(R Z5372 u127 127),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5847 u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6768,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5018,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5472 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6056,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3446,Z7054,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7136,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5053 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5505 u117 117) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6114,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3721,Z7633,Z289⟩,⟨Z1025,(R Z5136 u84 84),Z1025,Z1025⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5625 u96 96),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2698,Z6304,Z2698,Z2698⟩⟩,⟨⟨Z476,Z4259,Z476,Z476⟩,⟨Z1224,(R Z5257 u127 127),Z1224,Z1224⟩,⟨(R u40 Z2054 40),(R Z5746 u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2949 121),Z6532,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z647,Z4931,Z647,Z647⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨Z2330,(R Z5872 u127 127),Z2330,Z2330⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6885,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7297,(R u1 Z41 1)⟩,⟨Z899,(R (R Z5075 u84 84) u96 96),Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z5550 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6162,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z3782,Z7740,(R u71 Z320 71)⟩,⟨Z1077,(R (R Z5164 u84 84) u127 127),Z1077,Z1077⟩,⟨Z1888,(R (R Z5643 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6354,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4392,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1274 121),(R Z5308 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,(R (R Z5785 u117 117) u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6598,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z684,Z4963,Z684,Z684⟩,⟨(R u76 Z1436 76),Z5424,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2390 126),Z5984,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,Z7445,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z5092 u84 84),Z940,Z940⟩,⟨Z1744,(R Z5586 u127 127),Z1744,Z1744⟩,⟨(R u99 Z2656 99),Z6198,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3833,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1116,(R (R Z5183 u84 84) u117 117),Z1116,Z1116⟩,⟨Z1931,Z5670,Z1931,Z1931⟩,⟨Z2839,Z6402,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4468 u96 96) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1331,(R Z5345 u96 96),Z1331,Z1331⟩,⟨(R u108 Z2222 108),Z5829,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3048 121),Z6712,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4986 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,(R Z5440 u96 96),Z1487,Z1487⟩,⟨Z2431,Z6030,Z2431,Z2431⟩,⟨Z3390,Z6963,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3677,Z7529,(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,(R (R Z5117 u84 84) u96 96),Z977,Z977⟩,⟨(R u99 Z1796 99),(R Z5606 u96 96),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2677,Z6244,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),(R Z4123 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5209 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5700,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u40 Z2888 40),Z6456,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z609,(R Z4731 u127 127),Z609,Z609⟩,⟨Z1372,Z5380,Z1372,Z1372⟩,⟨(R u108 Z2279 108),(R Z5851 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3204 126),Z6793,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z788,(R Z5028 u127 127),Z788,Z788⟩,⟨Z1555,(R Z5480 u127 127),Z1555,Z1555⟩,⟨(R (R Z2504 u104 104) u128 128),Z6068,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,Z7074,(R u1 Z6 1)⟩,⟨(R u76 Z802 76),Z5039,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1566,Z5488,Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z3692,Z7555,Z247⟩,⟨Z982,(R (R Z5122 u84 84) u96 96),Z982,Z982⟩,⟨(R u99 Z1808 99),(R Z5612 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2682,Z6260,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z431 65),(R Z4168 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,(R Z5234 u127 127),Z1183,Z1183⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5715,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2926 u128 128),Z6484,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z624,(R Z4909 u84 84),Z624,Z624⟩,⟨Z1378,(R Z5393 u117 117),Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R (R Z5859 u117 117) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3209 126),Z6808,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7206,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5063 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1615 64),(R Z5512 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2589,Z6124,Z2589,Z2589⟩⟩,⟨⟨Z294,Z3738,Z7659,Z294⟩,⟨Z1044,(R Z5142 u84 84),Z1044,Z1044⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5632 u96 96),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2709,Z6316,Z2709,Z2709⟩⟩,⟨⟨(R u76 Z482 76),Z4308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5264 u117 117),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6548,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z653,Z4946,Z653,Z653⟩,⟨Z1399,(R Z5413 u117 117),Z1399,Z1399⟩,⟨Z2342,Z5962,Z2342,Z2342⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z7318,(R u65 Z62 65)⟩,⟨(R Z911 u84 84),(R Z5080 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5562 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2642 99),Z6174,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z3799,Z7757,(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5171 u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1898,(R (R Z5648 u96 96) u117 117),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6366,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4408 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1282,Z5320,Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5796,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6620,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨Z1464,Z5429,Z1464,Z1464⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z7491,Z164⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5097 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1754,(R Z5592 u96 96),Z1754,Z1754⟩,⟨Z2666,Z6222,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1124,(R (R Z5188 u84 84) u117 117),Z1124,Z1124⟩,⟨(R Z1971 u104 104),Z5680,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2851,Z6416,Z2851,Z2851⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4617 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1340,(R Z5350 u96 96),Z1340,Z1340⟩,⟨(R u99 Z2232 99),(R Z5836 u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),Z4991,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1498,Z5456,Z1498,Z1498⟩,⟨(R Z2450 u127 127),Z6040,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3425,Z6990,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7093,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5044,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1578 u15 15),(R Z5493 u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3708,Z7588,Z269⟩,⟨Z986,(R (R (R Z5126 u84 84) u96 96) u127 127),Z986,Z986⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5616 u96 96) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2686,Z6288,Z2686,Z2686⟩⟩,⟨⟨Z459,(R Z4179 u84 84),Z459,Z459⟩,⟨Z1195,(R Z5239 u96 96),Z1195,Z1195⟩,⟨(R u40 Z2038 40),Z5732,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u57 Z2939 57),Z6492,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z629,(R Z4915 u84 84),Z629,Z629⟩,⟨Z1385,Z5397,Z1385,Z1385⟩,⟨(R u108 Z2289 108),(R Z5864 u117 117),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 Z3221 64),Z6837,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3546,Z7246,(R (R u65 Z34 65) u67 67)⟩,⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨(R u64 Z1626 64),(R Z5516 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2602,Z6134,Z2602,Z2602⟩⟩,⟨⟨Z298,Z3756,Z7695,Z298⟩,⟨Z1054,(R Z5150 u84 84),Z1054,Z1054⟩,⟨Z1860,(R Z5636 u96 96),Z1860,Z1860⟩,⟨(R Z2717 u84 84),Z6340,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z491,(R Z4320 u96 96),Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z5276 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6564,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4952,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1407,(R Z5417 u127 127),Z1407,Z1407⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7401,(R u65 Z66 65)⟩,⟨(R Z916 u84 84),(R (R Z5084 u84 84) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1724,(R Z5576 u127 127),Z1724,Z1724⟩,⟨Z2646,Z6182,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z337 7),Z3806,Z7806,(R u7 Z337 7)⟩,⟨Z1105,(R Z5175 u84 84),Z1105,Z1105⟩,⟨Z1919,(R (R Z5652 u96 96) u127 127),Z1919,Z1919⟩,⟨Z2827,Z6380,Z2827,Z2827⟩⟩,⟨⟨(R Z545 u67 67),(R Z4443 u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5333,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z700,(R Z4979 u96 96),Z700,Z700⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5433 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2412,Z6008,Z2412,Z2412⟩,⟨Z3378,Z6938,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3663,Z7504,(R u76 Z182 76)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5108 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1759,(R (R Z5597 u96 96) u127 127),Z1759,Z1759⟩,⟨Z2670,Z6230,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z389 1),Z3864,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,(R (R Z5192 u84 84) u127 127),Z1128,Z1128⟩,⟨Z1975,(R Z5692 u127 127),Z1975,Z1975⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6438,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4659 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1349,Z5361,Z1349,Z1349⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5842 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3117 108),Z6753,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z758,(R Z5008 u117 117),Z758,Z758⟩,⟨(R u126 Z1536 126),Z5462,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6048,Z2454,Z2454⟩,⟨Z3441,Z6999,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7128,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5050 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5502 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2563,Z6108,Z2563,Z2563⟩⟩,⟨⟨Z286,Z3715,Z7595,Z286⟩,⟨Z990,(R Z5132 u84 84),Z990,Z990⟩,⟨(R u40 Z1831 40),(R Z5622 u96 96),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2694,Z6298,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z467 76),Z4221,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1205,(R (R Z5243 u96 96) u117 117),Z1205,Z1205⟩,⟨(R u40 Z2047 40),Z5741,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2946 57),Z6512,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,Z4921,Z641,Z641⟩,⟨Z1390,Z5401,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6845,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,Z7292,(R u1 Z38 1)⟩,⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨(R u1 Z1669 1),(R (R Z5520 u96 96) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2611,Z6148,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z3776,Z7732,(R u7 Z316 7)⟩,⟨(R Z1074 u117 117),(R Z5158 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1877,(R Z5640 u96 96),Z1877,Z1877⟩,⟨(R (R Z2741 u54 54) u61 61),Z6348,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4367 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5297 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6580,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,Z4959,Z679,Z679⟩,⟨(R u76 Z1423 76),Z5421,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),Z5978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3328,Z6909,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,Z7434,(R u65 Z70 65)⟩,⟨Z926,(R Z5088 u84 84),Z926,Z926⟩,⟨Z1735,(R Z5581 u117 117),Z1735,Z1735⟩,⟨(R u99 Z2651 99),Z6192,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3824,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1110,(R Z5180 u84 84),Z1110,Z1110⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨Z2833,Z6396,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z577 76),(R Z4463 u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1316,(R Z5342 u96 96),Z1316,Z1316⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5819 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u57 Z3034 57),Z6702,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z704,(R Z4983 u96 96),Z704,Z704⟩,⟨Z1481,(R Z5437 u96 96),Z1481,Z1481⟩,⟨(R Z2427 u15 15),Z6024,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3385,Z6951,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3671,Z7520,(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R (R Z5114 u84 84) u127 127),Z974,Z974⟩,⟨Z1763,(R Z5602 u96 96),Z1763,Z1763⟩,⟨Z2674,Z6238,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5696,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u40 Z2884 40),Z6448,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z593 76),Z4688,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1363,Z5375,Z1363,Z1363⟩,⟨(R u108 Z2276 108),(R Z5848 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3197 126),Z6769,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z782 u15 15),Z5019,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R Z1547 u96 96),Z5474,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u108 Z2481 108),Z6060,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3447,Z7055,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7172,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1611,(R Z5507 u127 127),Z1611,Z1611⟩,⟨(R (R Z2582 u54 54) u58 58),Z6116,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3722,Z7634,Z290⟩,⟨Z1027,(R (R Z5137 u84 84) u127 127),Z1027,Z1027⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5628 u96 96) u117 117),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2700,Z6308,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z477 76),(R Z4263 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5258,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u40 Z2055 40),(R Z5748 u117 117),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2950 121),Z6534,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨Z1394,(R Z5407 u127 127),Z1394,Z1394⟩,⟨Z2332,Z5954,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6886,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,Z7298,(R u1 Z42 1)⟩,⟨Z907,(R Z5076 u84 84),Z907,Z907⟩,⟨(R u65 Z1695 65),Z5551,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u35 35),Z6166,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 Z322 71),Z3783,Z7742,(R u71 Z322 71)⟩,⟨Z1079,(R Z5165 u84 84),Z1079,Z1079⟩,⟨Z1893,(R Z5644 u96 96),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6356,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4395,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5787 u127 127),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6600,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z686,Z4964,Z686,Z686⟩,⟨(R (R Z1442 u84 84) u96 96),Z5425,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6922,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,Z7451,(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R Z5093 u84 84),Z941,Z941⟩,⟨Z1746,(R Z5587 u96 96),Z1746,Z1746⟩,⟨Z2657,Z6200,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R Z5184 u84 84),Z1118,Z1118⟩,⟨(R u40 Z1937 40),(R Z5671 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2842,Z6404,Z2842,Z2842⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4477,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1336,(R Z5346 u96 96),Z1336,Z1336⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5831 u127 127),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u121 Z3058 121),Z6713,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4987 u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,(R Z5441 u96 96),Z1490,Z1490⟩,⟨Z2438,Z6032,Z2438,Z2438⟩,⟨Z3413,Z6972,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3679,Z7530,(R u71 (R u65 Z221 65) 71)⟩,⟨Z978,(R (R Z5118 u84 84) u96 96),Z978,Z978⟩,⟨(R u99 Z1797 99),(R (R Z5607 u96 96) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2678,Z6248,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z424 65),(R Z4128 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5221 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z5701 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u40 Z2897 40),Z6460,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z618,(R Z4732 u127 127),Z618,Z618⟩,⟨Z1373,(R Z5381 u127 127),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5852 u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u126 Z3205 126),Z6795,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z791 76),Z5033,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1557,Z5481,Z1557,Z1557⟩,⟨Z2507,Z6070,Z2507,Z2507⟩,⟨Z3458,Z7068,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43333 ok43333)
