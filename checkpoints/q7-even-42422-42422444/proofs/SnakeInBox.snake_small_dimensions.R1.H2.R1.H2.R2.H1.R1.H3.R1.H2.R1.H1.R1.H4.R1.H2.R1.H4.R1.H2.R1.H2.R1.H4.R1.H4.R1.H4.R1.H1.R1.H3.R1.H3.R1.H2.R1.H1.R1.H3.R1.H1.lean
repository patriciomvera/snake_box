import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 7231952429390097743908) (lf 57349)) (node (lf 1297089471455674384) (lf 1080989264223535204) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 69823216705591) (lf 7896107285733515526202) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 6125057697579801018376) (lf 14832853205) (lf 14832853205))) (node (node (lf 13490069641) (lf 3227973) (lf 101162049732664) (lf 13490069641)) (node (lf 31339370061861) (lf 9150566931048665137180) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167501956) (lf 9150666036628746534988) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727339076) (lf 6051225687487578062860) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1117010363385823272) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 882786895388737556) (lf 1957999) (lf 1957999))) (node (node (lf 12349259924) (lf 1116991671687872523) (lf 12349259924) (lf 12349259924)) (node (lf 105015777091751) (lf 8855274923874838855732) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 134701315129382) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130775) (lf 7010501423015074758682) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204357) (lf 3211559) (lf 765703203097755686) (lf 1204357)) (node (lf 1351717) (lf 131949851967499) (lf 1351717) (lf 1351717)) (node (lf 12685090993) (lf 1008908579568877626) (lf 12685090993) (lf 12685090993)) (node (lf 105785658228184424664186958) (lf 747672311913824264) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 999907975236288582) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 1026915279751708712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127008023109831) (lf 8855464092651374805076) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 882782497342226444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 774704907143184412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 126452293746728) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 134699301928968) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 765693306419363860) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008776339) (lf 918836587893719098) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 954862085505450036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 1103503967650562116) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007229) (lf 8191183115727181119514) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 855775195645329446) (lf 2483101701)) (node (lf 1026915284114751620) (lf 6641602571436743295004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 8043744296414825070664) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926440472734) (lf 882780299661443080) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 647185) (lf 3227993) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 1026920777309929512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933703852101) (lf 1008923972731666518) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243941) (lf 765688908372852748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12147990677) (lf 102263909990440) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770998051014) (lf 134700107235348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974931) (lf 82470351667222) (lf 974931) (lf 974931))) (node (node (lf 86322065875085) (lf 109960491941960) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039993) (lf 1080962875072053300) (lf 2039993) (lf 2039993)) (node (lf 53332287348809) (lf 134706147213416) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 999889283538255904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 96764003221552) (lf 13221798021)) (node (lf 127005875364007) (lf 9150485866255372320796) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311491) (lf 1035937873914544200) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843420) (lf 6272559594774731063308) (lf 1843420) (lf 1843420))) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (node (lf 846773498580123788) (lf 109959619084328) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13490503816) (lf 9150621008329054142554) (lf 13490503816) (lf 13490503816)) (node (lf 66528037642313) (lf 675621314945531924) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12282159251) (lf 136348770959400) (lf 12282159251) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 8855464070661142249516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 16442523680) (lf 14430150867) (lf 14430150867)) (node (lf 1108019663920054450) (lf 999881587628425238) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 117657073336406) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 963870384271835190) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558295504352788506) (lf 7305577260705321746440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 7010510435711887654948) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 855774096133701668) (lf 548869)) (node (lf 2885984291) (lf 125352782102539) (lf 2885984291) (lf 2885984291)) (node (lf 11732696719070564040734) (lf 7822338323837052616762) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305037) (lf 7231862342004387381256) (lf 15101305037) (lf 15101305037))) (node (node (lf 221195) (lf 3211591) (lf 891817186803892286) (lf 221195)) (node (lf 57728185999397) (lf 8855446047466539712540) (lf 57728185999397) (lf 57728185999397)) (node (lf 98530627489893313900199942) (lf 8412679184486756958292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727093284) (lf 6789095450437302304780) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 119855223881768) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 1117018060370149476) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 6125057704176870785044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 837769595577647158) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 7822320306140008218676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 1103478677137915946) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 6789149501329412243482) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3326247) (lf 8191147093527231856678) (lf 1335431)) (node (lf 55528894308389) (lf 136347898544139) (lf 55528894308389) (lf 55528894308389)) (node (lf 12752191664) (lf 1080966173606936634) (lf 12752191664) (lf 12752191664)) (node (lf 105785658223678075989245982) (lf 6789194527430081380360) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 112710479126669) (lf 3293521) (lf 999907975907491910) (lf 112710479126669)) (node (lf 102815948431523) (lf 900818886352863272) (lf 102815948431523) (lf 102815948431523)) (node (lf 8486466157489772093574) (lf 1035944470984310868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526567) (lf 6125057699778824273932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46731190509573) (lf 918820095219302428) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686353) (lf 6715425585324827770924) (lf 16174686353) (lf 16174686353)) (node (lf 5302214727) (lf 134699569905676) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 7231952420594004721684) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043492070650799079562) (lf 1116994971229945914) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 134703462678598) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438225983) (lf 8191246166121964421146) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 91266445148198) (lf 4630618117)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 891787499989942280) (lf 6510338137) (lf 6510338137))) (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 963872580610506792) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166948361) (lf 1035945570495938646) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 7231952416195958210572) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295670933) (lf 116557561364520) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 134700509429786) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 747680008495218710) (lf 679987) (lf 679987))) (node (node (lf 121506572181645) (lf 1008922874092453972) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814629402) (lf 9150422830154240180278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 6124949611188743929864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 91266444738592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3440955) (lf 855785090176237624) (lf 581639)) (node (lf 1035927981531652230) (lf 7896161312436369653788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 7231790286609372577804) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 99739700883462732043010058) (lf 1117012562812010586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487820872) (lf 6272586620770541846548) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14429905047) (lf 837764098019508268) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930791) (lf 1035922480751755308) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 1103483074781839396) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 765696601867157530) (lf 2007221) (lf 2007221))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 8855446061760190873654) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 6272568599774962565128) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 8191102056431446442020) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 909817291662245924) (lf 286731)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 12819292335) (lf 7896161328929044070458) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 6272640657369000624136) (lf 14832738461) (lf 14832738461))) (node (node (lf 1269899) (lf 3342663) (lf 891820484265033796) (lf 1269899)) (node (lf 57727649128457) (lf 1026906485403975708) (lf 57727649128457) (lf 57727649128457)) (node (lf 113812943986883) (lf 9150566961834990714964) (lf 113812943986883) (lf 113812943986883)) (node (lf 1099004218327990436) (lf 693631313797922828) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1117015860944044072) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1117024657439916144) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 7305649324896429572116) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85231410240267290920763402) (lf 963870385144250422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 900818889976905780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 134701986218032) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 6789167515727921758234) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7305739406784581795878) (lf 1597579)) (node (lf 125905692565667) (lf 900805692213231644) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 8855355999663247949896) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 7010591485112017682440) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552966797) (lf 3424597) (lf 122052099637328) (lf 112711552966797)) (node (lf 12550791339) (lf 1026919677798285352) (lf 12550791339) (lf 12550791339)) (node (lf 48933166964805) (lf 8412697199984778100822) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 7010501415318493364236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981046450943836164) (lf 1035913683047514123) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8412535047308448284716) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 1103478675124649996) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 891794095449096212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 102263910547514) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 9150593965840568942644) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 16442392656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040481) (lf 999883785980543002) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 828755796904312874) (lf 10000343173)) (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9150593976835685220424) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 999873890375893000) (lf 6510338081) (lf 6510338081))) (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 102263037575208) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874249) (lf 8412724223781565628506) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 7231979437793722482700) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283269) (lf 125353654517800) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8265105209906579554348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 134701180551200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 828744801788035094) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 1117009264881107028) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105016045559979) (lf 900819989488533558) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495457864) (lf 630578719991365640) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326217) (lf 104460584468512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3162431) (lf 882806687403638840) (lf 1630343)) (node (lf 22542605918217) (lf 8855392004271011168284) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 8412724216084984234060) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 666609716570521612) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957261) (lf 3228009) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 1026937269984591912) (lf 3154468903) (lf 3154468903)) (node (lf 120410416455883) (lf 1026943868799320160) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 7305604288900155785236) (lf 16040878251) (lf 16040878251))) (node (node (lf 118209782210711) (lf 1116987274916986924) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 7379517383576880857140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569875) (lf 134701180911652) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 891797393312579610) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095703) (lf 1117015860944044039) (lf 12819095703) (lf 12819095703)) (node (lf 1548461) (lf 9150611981338590085174) (lf 1548461) (lf 1548461)) (node (lf 122610245001371) (lf 693629111553441800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 765702103586127908) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 999889283538681892) (lf 548899)) (node (lf 15235080355) (lf 126453166358630) (lf 15235080355) (lf 15235080355)) (node (lf 860289795624386718) (lf 954865384040333370) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701915) (lf 7305658325498614562824) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 42333143965709) (lf 3244363) (lf 107759119564868) (lf 42333143965709)) (node (lf 89464347826477860678582280) (lf 1080949680932519964) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 8855446078252865290324) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 747674506507845644) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 1117018059967332392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 112713499443340) (lf 1103473177297993736) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194287) (lf 6494001592850987663380) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407194837147) (lf 1080963975456096310) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 7896161325630509187124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 134702925938750) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905708437688) (lf 7231952423892539605018) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 8191183122324250886182) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1035913683047612444) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 8265096218100487585864) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 855758701360300040) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 7527046286980976582794) (lf 3359063) (lf 122052770775128) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 98964502642728) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 8412724221582542372950) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071983720075411622) (lf 738667311682322444) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14295408787) (lf 98965375057960) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 837764097147093036) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 16175186096) (lf 81370840498196) (lf 16175186096) (lf 16175186096))) (node (node (lf 18143888187405) (lf 1026930675532202056) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1026919679543509044) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 134705073340504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 792723697592205344) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 828759095439196208) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 837755301054070812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713432342723) (lf 9150611991234194735176) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101313244) (lf 5682263784414951669772) (lf 15101313244) (lf 15101313244))) (node (node (lf 1433739) (lf 3318163) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 1026930672914726952) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490503876) (lf 1008926171754922074) (lf 13490503876) (lf 13490503876)) (node (lf 62129454227497) (lf 891789697402585100) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256777031044682629126) (lf 131948911853579) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 981879285223211052) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 134703462531104) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 909809595080851478) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 6051198663690790535176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 6980042784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 891813888269008952) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 8265105201110486532124) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 9150611993433217990732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 5682272791614206427148) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 116556688949288) (lf 7449468967) (lf 7449468967)) (node (lf 14698520779) (lf 9150666047623862812768) (lf 14698520779) (lf 14698520779)) (node (lf 15973761194) (lf 747678904554356756) (lf 15973761194) (lf 15973761194))) (node (node (lf 12416376969) (lf 981883684142137396) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730989123407757334) (lf 8412535051706494795828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 1103478676869480486) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 6125057707475405668378) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297054836638056464) (lf 123154363039840) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 765686706262507528) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 828752496758816804) (lf 90117)) (node (lf 1297089471455658000) (lf 1117018060974129252) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 69823216672815) (lf 8412616119798322495546) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 6493992579054663139336) (lf 14832853197) (lf 14832853197))) (node (node (lf 900799099506311300) (lf 3260741) (lf 101162049798200) (lf 900799099506311300)) (node (lf 26940786647049) (lf 981870489130188828) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1080976069211586636) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 6125012663782550487052) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 11879456905) (lf 3424627) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 117656200593448) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 891794094777696276) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165137297544) (lf 1116991672963498036) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015777091735) (lf 9150422829054728552500) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 134701315194918) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 8191093043734633545754) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335429) (lf 3227943) (lf 6789194543922755797030) (lf 1335429)) (node (lf 55528088969251) (lf 131950724497520) (lf 55528088969251) (lf 55528088969251)) (node (lf 104466222612656) (lf 9150611983537613340730) (lf 104466222612656) (lf 104466222612656)) (node (lf 105784551419033653416149022) (lf 6494019600652427411464) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017453136398098442) (lf 3211601) (lf 108858631127110) (lf 81000834017453136398098442)) (node (lf 10994520702000933650442) (lf 1080958476085461032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7896134315035445444742) (lf 9150611997831264501844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 891789696731185164) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 810733704162213916) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1117024657037197352) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 134699302060040) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 765693307493105684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073901723) (lf 954865384912748602) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 134703328591940) (lf 122609976631447) (lf 122609976631447)) (node (lf 1810621) (lf 828747000811290650) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 909818391173873702) (lf 4630585349)) (node (lf 1026919682161262724) (lf 8412490002516081475612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161633475) (lf 8265105225299742343240) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 882780300735184904) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 385035) (lf 3277145) (lf 385035) (lf 385035)) (node (lf 1351106279510458404) (lf 1080963973643681832) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729796874309) (lf 9150611998930776129622) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 792710505600253964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295474325) (lf 109960223064104) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 900814491930394668) (lf 12550824099) (lf 12550824099)) (node (lf 44535523156041) (lf 134700107366420) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 6272631657866327261206) (lf 974899) (lf 974899))) (node (node (lf 121506572230805) (lf 1117004865827602443) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 1116991672091082804) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 792724797103849504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3522871) (lf 999895880608448560) (lf 73735)) (node (lf 819750800901554310) (lf 900805695837372444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182403) (lf 9150666034429723279432) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (node (lf 846771849111306380) (lf 954875276826345512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490487432) (lf 1035947769519194202) (lf 13490487432) (lf 13490487432)) (node (lf 66528037642281) (lf 693635708623208468) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429642899) (lf 8456044555) (lf 14429642899) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 9150611975841031946284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 1103473179177041956) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1071939182069088278) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 8412697182392592056374) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12765570287405265141786) (lf 666607517010395144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 7231871364596804927524) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 882795692824231972) (lf 155655)) (node (lf 2886000675) (lf 125353654730852) (lf 2886000675) (lf 2886000675)) (node (lf 12819325111) (lf 7896125300132025040954) (lf 12819325111) (lf 12819325111)) (node (lf 15101304989) (lf 7305649318299359805448) (lf 15101304989) (lf 15101304989))) (node (node (lf 352267) (lf 3227975) (lf 104460584615998) (lf 352267)) (node (lf 57727112224777) (lf 9150593952646429409308) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 8855401042256591503444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 7010456379322219577356) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1026943867054456872) (lf 12819226791) (lf 12819226791)) (node (lf 1495237412451287052) (lf 9150666050922397696102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291535) (lf 6493992585651732906004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 50029725442067) (lf 918834388870463542) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841255) (lf 8265042163909842763828) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 1103489672254357546) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028512710705334) (lf 8191102050933888303130) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597575) (lf 3408169) (lf 792724800862027814) (lf 1597575)) (node (lf 55528894341157) (lf 136348771008632) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617973936) (lf 1116994970625966138) (lf 12617973936) (lf 12617973936)) (node (lf 123710025195735) (lf 7305703361494888349704) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552868493) (lf 3342673) (lf 1071965570348154950) (lf 112711552868493)) (node (lf 11611234467) (lf 954862082686615592) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 9150666041026793046100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 6272631652368769122316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801187861) (lf 954848892238331932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 8264952087519248678956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 7584211025) (lf 7305739396888977145876) (lf 7584211025) (lf 7584211025))) (node (node (lf 8043618172539944263818) (lf 1116994970222805003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524279136297) (lf 981883683269722164) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068439) (lf 134703462809670) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884494345342271550) (lf 891797395594592282) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 999890383721447462) (lf 4630683653)) (node (lf 30239724216359) (lf 8412526031313100505116) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 74772696924168) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370723245044590002182) (lf 3440987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 1008908577555300392) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729259970569) (lf 9150666042126304673878) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 7453313345080875483148) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626117) (lf 117656804573224) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 8486457131592242069548) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192781) (lf 1103472078994309146) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 765694407004733462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 846763051944411276) (lf 1026937272333533268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814563866) (lf 8265042165009354391606) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 96764002959392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3473723) (lf 8191210153817619808312) (lf 1122439)) (node (lf 8486322024707295297670) (lf 8265096193911231774748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 954875279644983372) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 3359079) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 112158642372648) (lf 3288719399) (lf 3288719399)) (node (lf 12175202411205714526218) (lf 8486529217773582450784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108807456308923179341512744) (lf 6789095454835348815892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985488019) (lf 918828891312324652) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930775) (lf 9150666019036560490540) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 1103486373316771876) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 828746997589868570) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579287) (lf 119856096591962) (lf 10671579287) (lf 10671579287)) (node (lf 12685107373) (lf 9150593966940080570422) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 7305586267904576503816) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 747687705076613156) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3211553) (lf 90165859713060) (lf 548875)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 8265136760400524181660) (lf 6494001586253917896712) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1400971) (lf 3408201) (lf 891820485338775620) (lf 1400971)) (node (lf 57728185999369) (lf 9150620974244193681436) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497987) (lf 981901275455766612) (lf 118210990497987) (lf 118210990497987)) (node (lf 134155788124324) (lf 693631314334793740) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 123153758814248) (lf 62125695672361) (lf 62125695672361)) (node (lf 121509793849485) (lf 1103458883646619656) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538181550126) (lf 7453223277486374420500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85232590831888008332066826) (lf 981884783653765174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 134701986283568) (lf 52232775721031) (lf 52232775721031)) (node (lf 8120901689) (lf 765696606027989018) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335443) (lf 3195179) (lf 7453313359374526644262) (lf 1335443)) (node (lf 125906229436579) (lf 954848888546983964) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033746499) (lf 9150503904843137646664) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 7305739390291907379208) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 6346382602072256233604) (lf 3473749) (lf 6980042832) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 1035926877187244072) (lf 12550758563) (lf 12550758563)) (node (lf 40136939708425) (lf 8486484176279750525014) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7231862344203410636812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981059645083369476) (lf 1116978477548142603) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 134699570298892) (lf 7449862223) (lf 7449862223)) (node (lf 7583965233) (lf 891794097059708948) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236565) (lf 1008916274136809479) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 1008905281033994292) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 134705073340496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991345) (lf 84669375381530) (lf 991345) (lf 991345)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 891806191687614506) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 819740902544556060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 1008916276150272072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 74773770731528) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 8486511200076538052698) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 855760901994168332) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957683957892) (lf 126452897726504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 9150548925446248644652) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298487312) (lf 134701314785312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 8191210135125922136086) (lf 2007219) (lf 2007219))) (node (node (lf 990895282651824268) (lf 1117009263874179083) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 103916399583387) (lf 9150503894947532996662) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987498056) (lf 630578721601978376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 107759119400992) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3244351) (lf 882806689014251576) (lf 1122313)) (node (lf 57727112241189) (lf 9150539909450900865052) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840311429) (lf 8486511192379956658252) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 8191020978444014092300) (lf 1892579) (lf 1892579))) (node (node (lf 2214731785) (lf 3309929) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1035944469373550632) (lf 4228243499) (lf 4228243499)) (node (lf 13893214411) (lf 8855473106447699329120) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 693635711844433940) (lf 16040681643) (lf 16040681643))) (node (node (lf 7896026205551422750854) (lf 94567329153068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 7896026217641687826484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 134701180977188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 84667764310042) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 1548445) (lf 1026920779055136822) (lf 1548445) (lf 1548445)) (node (lf 120410684874907) (lf 7010456377123196321800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 6789194542823244169252) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 90166933520420) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1117024658043895920) (lf 12013887651) (lf 12013887651)) (node (lf 12819341497) (lf 8855401027962940342330) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701911) (lf 747672310303211528) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 42334217805837) (lf 3342667) (lf 999906876395864132) (lf 42334217805837)) (node (lf 89464347826477860678565896) (lf 1116978477951549468) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023060679) (lf 9150593983432754987092) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616103) (lf 765688905285763084) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 125352782102568) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960038027404) (lf 1103478674856214536) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507192058063) (lf 6789149498030877360148) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102814874558611) (lf 1116992771199516683) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 8265096207105371308084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 7305739400187512029210) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1089541) (lf 3391789) (lf 828753597881057318) (lf 1089541)) (node (lf 125906229436549) (lf 1080949679992406044) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 8412670170690432434248) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 855758702970912776) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 130849266532440) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 900819985864507432) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745223) (lf 8486511197877514797142) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108012517094375590) (lf 6494001588452941152268) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516339626131) (lf 100064618266664) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 14966972615) (lf 1103475377126588436) (lf 14966972615) (lf 14966972615)) (node (lf 16175186096) (lf 6051225692985136201750) (lf 16175186096) (lf 16175186096))) (node (node (lf 1279039888305635348) (lf 1117002667811340360) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515701) (lf 9150620987438333214772) (lf 1515701) (lf 1515701)) (node (lf 53332287348821) (lf 16442523736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 828752495148040224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 855780693203468336) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8265042150715703230492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853827) (lf 1026930674659786824) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101313244) (lf 666609712812425228) (lf 15101313244) (lf 15101313244))) (node (node (lf 1695883) (lf 3342687) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 1035937872303685672) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514207752328) (lf 8855464095949909688410) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500738633) (lf 891789699013197836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256777044238822162438) (lf 131950724382760) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 8412724198492798189612) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 16442327072) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 999881586957221910) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 1008923973604081750) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 9150539923744552026166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 6124985639985762959368) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152083120300038) (lf 3547567) (lf 8781541992974418231352) (lf 9740205152083120300038)) (node (lf 31338833174537) (lf 9150548916650155622428) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 1026932873683042380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 6789077436038792790028) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1008923970718318632) (lf 7449600047) (lf 7449600047)) (node (lf 14698537163) (lf 1080987064327864416) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 765693303332274196) (lf 15973564586) (lf 15973564586))) (node (node (lf 12416360585) (lf 1008905281906409524) (lf 12416360585) (lf 12416360585)) (node (lf 93696104730988573316399126) (lf 8855256909476329340980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531272257522516036) (lf 1103483074916057126) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756950164884652048) (lf 123153758814219) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 1080963974583681078) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 792708304429383688) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 792723700276658212) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8191183121224739258404) (lf 155653)) (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 9150485882748046737466) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 6789140484234552836104) (lf 14832853149) (lf 14832853149))) (node (node (lf 1138699) (lf 3342661) (lf 999900279326097464) (lf 1138699)) (node (lf 57727649128485) (lf 8412724189696705167388) (lf 57727649128485) (lf 57727649128485)) (node (lf 56630151028807) (lf 1117004866230616140) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134550210374361710628) (lf 6272586616372495335436) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 96766755176584) (lf 3506547) (lf 96766755176584) (lf 96766755176584)) (node (lf 11745452199) (lf 1080983764853276712) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 9150666049822886068324) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 81369229426708) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12349259912) (lf 98964502642699) (lf 12349259912) (lf 12349259912)) (node (lf 101717107859607) (lf 837768495193604148) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1103503965637296166) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 738675008263716890) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597573) (lf 3260711) (lf 7305703377987562766374) (lf 1597573)) (node (lf 29140078370853) (lf 136347898544135) (lf 29140078370853) (lf 29140078370853)) (node (lf 12752224440) (lf 9150620990736868098106) (lf 12752224440) (lf 12752224440)) (node (lf 105785658228184424664121374) (lf 7010528434717234380808) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112709673787525) (lf 3244369) (lf 999907975236354118) (lf 112709673787525)) (node (lf 102816082665643) (lf 1116987273641295912) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1026937271729553492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 76971182915596) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 29139004465171) (lf 819740903416971292) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 131949851967528) (lf 16174686381) (lf 16174686381)) (node (lf 6376005711) (lf 1103463281961631756) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7231916391796985692180) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 1008908580441292858) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 9150548929844295155764) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1103512763743715396) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376365244) (lf 882790196339834906) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 91266445082662) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 9150359765465805717532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 891787498379329544) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 3342681) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 1116992771199516712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535120437257) (lf 1026938371241181270) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 792710507210866700) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12147925125) (lf 112159514787880) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 1103472078725873686) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 738672809240461334) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 1117004867103031372) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 8412553067204515938358) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 5682227753418909384712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 828753594659684384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3359035) (lf 96764003287088) (lf 188423)) (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 1080973870188331080) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 6789068428839538032652) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (node (lf 846773498580074636) (lf 1008918473160097832) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 9150666044325327929434) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 6051225691885624573972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12282224791) (lf 9329164328) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424645268) (lf 1026915281496997932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916739) (lf 1103475378200330276) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 738675003700281370) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 1035947767908483083) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350219) (lf 666607518621007880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 882795693897973796) (lf 548871)) (node (lf 11208532131) (lf 1080990361923141643) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 738665111585325064) (lf 14832804045) (lf 14832804045))) (node (node (lf 614411) (lf 3260743) (lf 104460584681534) (lf 614411)) (node (lf 31339370061833) (lf 1008892086894460956) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848774) (lf 9150548947436481200212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134155788370116) (lf 7231817308207136849932) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1035951066443415592) (lf 16040452263) (lf 16040452263)) (node (lf 1495239061920055308) (lf 1080990362862747750) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503584177088541540430) (lf 6789140490831622602772) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 50031738724379) (lf 954863185889493046) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 8412616116499787612212) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 134701583761450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 747682207518474266) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3457321) (lf 7010591501604692099110) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 792708307113869320) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293049477) (lf 3375445) (lf 111057654382666) (lf 95118293049477)) (node (lf 12550774955) (lf 963869282075574312) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 1080980467258097748) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 6493992581253686394892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801122309) (lf 981870490002604060) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 1103473177566429196) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 828743702276407316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119913) (lf 8412724202890844700724) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 134703731048522) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040505) (lf 84668301574170) (lf 1040505) (lf 1040505)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 792726999885283370) (lf 4630814725)) (node (lf 56628003282983) (lf 9150395794262824747036) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 981894678385999944) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338129) (lf 999873890375827464) (lf 6510338129) (lf 6510338129))) (node (node (lf 1187979) (lf 3490139) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1080966172666970152) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333810761) (lf 1080981566769725526) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243881) (lf 828739302619283468) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525670533) (lf 119856096297000) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 9150539918246993887276) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192777) (lf 134700509823002) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 792716004769005590) (lf 2023669) (lf 2023669))) (node (node (lf 990878240020267148) (lf 1026937272601968724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1414162721943142426) (lf 8412616117599299239990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 6493884492663606050824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 855785088431357984) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3506491) (lf 855785091249979448) (lf 1237127)) (node (lf 26940786663461) (lf 8412670146501176623132) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 963882478899740748) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 7453151215494289850380) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3539303) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 12175256455500821782538) (lf 8855464099248444571744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 108807751488355205487591464) (lf 7010456383720266088468) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118208171532435) (lf 1035922479140667403) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1080958477025542188) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1103489671851704356) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 855768595756744730) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 1026943869671735392) (lf 12819095707) (lf 12819095707)) (node (lf 12685107357) (lf 1008906380545622070) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 675614716265152520) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 6494019616045590200356) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 999889283538616356) (lf 286739)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 8855392020763685584954) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 6789149491433807593480) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 3162443) (lf 107758045757508) (lf 1663115)) (node (lf 89464347826477860678582308) (lf 1035913684658733084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127007083520195) (lf 8412724220483030745172) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 1035953265466703912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 134699301470216) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 738671708118220820) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957989897410068490) (lf 1008906381418037302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 9150503893848021368884) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 134701986414640) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543862660726840) (lf 792718203792261146) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597587) (lf 3244331) (lf 828753596270444582) (lf 1597587)) (node (lf 99517413499013) (lf 1008892084880736284) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 918844283602698312) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 828737103596027912) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7526974222789667537028) (lf 3490133) (lf 122052770775120) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 1080962874132037672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852103) (lf 8855419057754612645974) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846534) (lf 7305649320498383061004) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10537312403) (lf 1116978478823964700) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 819749698637578284) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 134699570495500) (lf 13893198023) (lf 13893198023)) (node (lf 1974510) (lf 909808493958610964) (lf 1974510) (lf 1974510))) (node (node (lf 18143888236557) (lf 1008916274136809483) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 8855464075059188760628) (lf 1515703) (lf 1515703)) (node (lf 1108003719927611542) (lf 16442523728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991329) (lf 747687700647411744) (lf 991329) (lf 991329)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 93465468338218) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8855274910680699322396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288929) (lf 999873891047030792) (lf 6510288929) (lf 6510288929))) (node (node (lf 1695889) (lf 3244383) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 954873077803057192) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877828) (lf 8855446081551400173658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 7305793435686459179020) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 126453166161960) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 963864886713696300) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 134701985955872) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 855766399552307222) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 918834387998048310) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987481672) (lf 5682263782215928414216) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 108858631045152) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3277119) (lf 891813886658396216) (lf 9740061023700435124228)) (node (lf 31339370061863) (lf 954848891365916700) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 666609717644263436) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 3162479) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1080980466318344232) (lf 7449468971) (lf 7449468971)) (node (lf 120410282221763) (lf 9150621011627589025888) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 693635712381304852) (lf 15235375275) (lf 15235375275))) (node (node (lf 10134659209) (lf 819754097556504628) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407855638) (lf 8043600170231632674868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1103503965503078436) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 84668301180954) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 9150620988537844842550) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 738665108095631368) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 7010555471708161441828) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 999889284209819684) (lf 1106053)) (node (lf 15235113123) (lf 1117024657037197323) (lf 15235113123) (lf 15235113123)) (node (lf 12819341489) (lf 9150566947541339553850) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701855) (lf 747672310840082440) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 909835983359918150) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 954857684640038952) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 1008922873220038740) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 828739301008474124) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 9060024331) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1080990361923141672) (lf 11879702701) (lf 11879702701)) (node (lf 120960037978252) (lf 1103489669972656136) (lf 120960037978252) (lf 120960037978252)) (node (lf 132507192058031) (lf 747678908983590932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407060603027) (lf 1116992772475125814) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 8486457135990288580660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 134703328395332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712106168) (lf 828746999200677914) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 872488965) (lf 3440941) (lf 8781478932684030279718) (lf 872488965)) (node (lf 810742502000967812) (lf 1116978477548240924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 9150539933640156676168) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973726) (lf 7305793433487435923464) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 253969) (lf 3178841) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 963870381587218472) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 8855446079352376918102) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 6789149493632830849036) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136283283) (lf 100059182333963) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 8265042159511796252716) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 1103478675661520916) (lf 16040714439) (lf 16040714439)) (node (lf 1974448) (lf 8191048005539336503318) (lf 1974448) (lf 1974448))) (node (node (lf 1279038238836817932) (lf 1117002668079775816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 1035926878798266420) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 134706147213400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 882795691481792544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 891809490222497840) (lf 11074183301)) (node (lf 127005338427555) (lf 8412616103305648078876) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907571876035) (lf 8855473093253559795784) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101313244) (lf 6051198665889813790732) (lf 15101313244) (lf 15101313244))) (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 1080973869248479272) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 110514207752328) (lf 9150612001129799385178) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500738601) (lf 76972793921548) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777044239291965446) (lf 136348502523944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424759972) (lf 9150593961442522431532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 16442392608) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 82470352060438) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 1035945571099918422) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844221098) (lf 954863185017077814) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224275482) (lf 6493920521460625080328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9731907717) (lf 3178821) (lf 909828285167910968) (lf 9731907717)) (node (lf 57728185999399) (lf 963856090620674076) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 9150621000632472748108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 675616916899020812) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 1026938369496236072) (lf 11879702699) (lf 11879702699)) (node (lf 14698504387) (lf 1117015861346893920) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 828743699054985236) (lf 15168258218) (lf 15168258218))) (node (node (lf 101165137297544) (lf 1026919680415924276) (lf 101165137297544) (lf 101165137297544)) (node (lf 101717107957927) (lf 9150404814656219037748) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522515988) (lf 1103489671985922086) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 6493992588950267789338) (lf 7986667575) (lf 7986667575))) (node (node (lf 1297089471455674396) (lf 123154631475296) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 34638576148527) (lf 1116992771602710582) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 891787497707929608) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 792723701350400036) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3326235) (lf 828752498369429540) (lf 286725)) (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 11732696719070832476190) (lf 900822188511789114) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 7010501413119470108680) (lf 15101305045) (lf 15101305045))) (node (node (lf 106507) (lf 3162439) (lf 1071957873766760504) (lf 106507)) (node (lf 31338833158153) (lf 8486511165991677591580) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 8265105231896812109908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 6493947545257412608012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1117012562409111592) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 1080989263351119972) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 81369766297620) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12349243528) (lf 98965375664180) (lf 12349243528) (lf 12349243528)) (node (lf 135802102669479) (lf 7527172400960118521908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 134701315325990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 6272640667264605274138) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3309863) (lf 792724799788285990) (lf 1204359)) (node (lf 55528357437477) (lf 136348502573176) (lf 55528357437477) (lf 55528357437477)) (node (lf 12752224432) (lf 9150666026733141884986) (lf 12752224432) (lf 12752224432)) (node (lf 105785658228184424395685918) (lf 7231889363602151653384) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 95118293082253) (lf 3260753) (lf 108858631192646) (lf 95118293082253)) (node (lf 11745468587) (lf 94566456066088) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9150621005030519259220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 76971719786508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004465157) (lf 837755301926486044) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 136347898544168) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449747535) (lf 1103466580496564236) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 792714905257377812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6862900449933387776138) (lf 1080966174479351866) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 31339772813353) (lf 963869284760207412) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 134703462613062) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523604031) (lf 891797393983979546) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 999890383050309670) (lf 2483134469)) (node (lf 1026919682631049348) (lf 774704906270769180) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8338874188302428700867) (lf 963880279876485192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 891787498916200456) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 100064014286888) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57730333745221) (lf 9150621006130030886998) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498665) (lf 7010591487311040937996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14295408773) (lf 116557292929064) (lf 14295408773) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 918828890439909420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 134700241584150) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 6789149499130388987926) (lf 811059) (lf 811059))) (node (node (lf 121506572230797) (lf 112159515197516) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629418) (lf 8855274924974350483510) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 630578716770140168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 91264834125856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3391803) (lf 999895881279586352) (lf 319495)) (node (lf 1035927981061849222) (lf 918820094346887196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1117002667207360584) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024067) (lf 7010429357724455305228) (lf 6913024067) (lf 6913024067))) (node (node (lf 7600842271574581133446) (lf 3506533) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 1080983765792981082) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 6125012668180596998164) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429708439) (lf 819749699509993516) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1103478676735262756) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 747682203089240090) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 6375596055) (lf 6375596055)) (node (lf 1548475) (lf 8486511180285328752694) (lf 1548475) (lf 1548475)) (node (lf 122610379350171) (lf 6124994647185017716744) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 747687704002871332) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 909817290588504100) (lf 155659)) (node (lf 11476967587) (lf 1080990363735162982) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 918836587021303866) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 738665112659066888) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155211) (lf 3293511) (lf 891820483728162884) (lf 1155211)) (node (lf 57728186064937) (lf 9150611967044938924060) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217821735768159698950) (lf 963886876946251860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370084) (lf 7305604284502109274124) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1080987063388209192) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849541) (lf 1117019159881777254) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143398363182) (lf 7231862348601457147924) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738740763) (lf 963870384875814966) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 9150485879449511854132) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 1103489672657010736) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121032793) (lf 6494019610548032061466) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1335435) (lf 3522857) (lf 7231952430489609371686) (lf 1335435)) (node (lf 99517413499043) (lf 810733698323644444) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 8412634141893413404744) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 792708308187611144) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112710479093893) (lf 3391829) (lf 111057654448202) (lf 112710479093893)) (node (lf 11745452195) (lf 1008905279020367912) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 1117009264277127252) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 6789140486433576091660) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182836931262867980292) (lf 1008892087766876188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 810742499382820908) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 1103475376589717516) (lf 6375989319) (lf 6375989319)) (node (lf 7584161873) (lf 855765300040679444) (lf 7584161873) (lf 7584161873))) (node (node (lf 8043618172539877081226) (lf 102263037575179) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 8486511179185817124916) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 134703731245130) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040497) (lf 84669375315994) (lf 1040497) (lf 1040497)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 828755795830571050) (lf 9463472261)) (node (lf 56628540153895) (lf 810733703289798684) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042054213) (lf 8412724213885960978504) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 74773770665992) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1116994970222805032) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852041) (lf 1117010363788755030) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 828739304229896204) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136348821) (lf 123154631229480) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 954857687458938924) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 101553310987325458780586000) (lf 134700510019610) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 8191183113528157863958) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873428) (lf 1035944469373550603) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11584834533905444192282) (lf 9150485880549023481910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691792317210438565960) (lf 7305541231908302716936) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 101162049536032) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3522875) (lf 7453367412465659838520) (lf 1368199)) (node (lf 31338833174565) (lf 8486457122796149047324) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 9150566957436944203852) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 666609716033650700) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473613) (lf 3178857) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 9150612004428334268512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7231817312605183361044) (lf 16040878283) (lf 16040878283))) (node (node (lf 118209782145171) (lf 1116987273641295883) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 1116987274044571692) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1103490771363348516) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 882790193923620890) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966579355) (lf 1035951066443415563) (lf 14966579355) (lf 14966579355)) (node (lf 1548469) (lf 8486529194683838267446) (lf 1548469) (lf 1548469)) (node (lf 122610245066907) (lf 675614717875765256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 7010528450110397169700) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 90166933454884) (lf 548883)) (node (lf 12013854883) (lf 126452293746699) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 9150539925943575281722) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034775) (lf 7010510420318724866056) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155085) (lf 3195211) (lf 107759119499332) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 9150666010240467468316) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118211393167559) (lf 8486511196778003169364) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273482311) (lf 738667307118886924) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1080989262411497512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960038027460) (lf 1103472077786349576) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194319) (lf 738671708655091732) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008792731) (lf 1026920779927552054) (lf 102815008792731) (lf 102815008792731)) (node (lf 135801968320663) (lf 918833288486420532) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 134702523285560) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122612) (lf 7010591495007622332442) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 1597603) (lf 3309867) (lf 828753596807315494) (lf 1597603)) (node (lf 125906229502117) (lf 1026906483658653724) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 7896161336625625464904) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 828737105206640648) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7527046280383705464964) (lf 3539285) (lf 130849266532432) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1116991671687872552) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9150566962934502342742) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 738667310608580620) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12147925139) (lf 85771236130844) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 9150422824656682041388) (lf 12550840499) (lf 12550840499)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 16175186096) (lf 81370840432660) (lf 16175186096) (lf 16175186096))) (node (node (lf 15944730714125) (lf 1008916277022687304) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 9150611980239078457396) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553853078) (lf 134706147213392) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 925793) (lf 765702099425329184) (lf 925793) (lf 925793)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 93465468403754) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 9150422815860589019164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904068) (lf 8855464086054305038408) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510223393) (lf 5534689831825006821388) (lf 6510223393) (lf 6510223393))) (node (node (lf 1302667) (lf 3277151) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1008916274136809512) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 9150593986731289870426) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 882782499758440460) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10256632915856606773254) (lf 131948911853575) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 9150566939844758159404) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461164236816) (lf 134703328296992) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 891795196571336726) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 116557561708628) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8265096208204882935862) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 666607513789169672) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 6979977248) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3309887) (lf 8191246182614638837816) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 8043744272225569259548) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1008918475173527628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 3260783) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 13758980291) (lf 1035951068054077536) (lf 13758980291) (lf 13758980291)) (node (lf 15973761226) (lf 738671705165398036) (lf 15973761226) (lf 15973761226))) (node (node (lf 12416376981) (lf 837768496066019380) (lf 12416376981) (lf 12416376981)) (node (lf 93696104703966975552176150) (lf 8264961099116549947444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972369429) (lf 134701181108260) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 84669374922778) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552459926) (lf 1117015862219309152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 1035927978309894198) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 747672307484590088) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 7231916400593078714404) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 6789167522324991524902) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1117024658312331376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 9150593969139103825978) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 8191102041038283653128) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 108857557385286) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1008900880973791272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023044291) (lf 8486529211176512684116) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 855760899175350284) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 85771235426332) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 1117019159478976552) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 134699301863432) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7231889370199221420052) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073885339) (lf 100064887291958) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 9150539922645040398388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 134703328460868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007261) (lf 828746999737548826) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8191210143922015158310) (lf 1409359877)) (node (lf 1026919682631049378) (lf 85770363011100) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161600707) (lf 954873080621727816) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 882780299124572168) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 385041) (lf 3211609) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1008906378532012072) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 9150593984532266614870) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 747674510937079820) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537312389) (lf 100064886702120) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 8412616112101741101100) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 1103489670777962516) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 693636812966674454) (lf 974947) (lf 974947))) (node (node (lf 1279039888305586188) (lf 109960223506504) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 134705073422430) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 90165859352608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 909823888732012592) (lf 13221666949)) (node (lf 127005875298467) (lf 8855337961075482624028) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 9150620998433449492552) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843422) (lf 6124985642184786214924) (lf 1843422) (lf 1843422))) (node (node (lf 1695879) (lf 3375461) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 1117002666804314152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514207752328) (lf 1026940570264436826) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731139051561) (lf 76972793987084) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 84023517546408279781031942) (lf 136347495235595) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 1008900882987483180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 134705073340448) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 82470352125974) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 117656804900950) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 9150548930943806783542) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224209946) (lf 6789068426640514777096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 6789149506826970382372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490004101) (lf 3195205) (lf 909828286778523704) (lf 13490004101)) (node (lf 57727112241161) (lf 8265123215508996046876) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1035940072937799756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 693631310576697356) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1080981565829988392) (lf 11879702695) (lf 11879702695)) (node (lf 8043708269824413548682) (lf 8855473108646722584676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 855765297221861396) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10067542152) (lf 1035926877187244043) (lf 10067542152) (lf 10067542152)) (node (lf 101717107957911) (lf 819754096684089396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 1103490771497566246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 6789140494130157486106) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164884652048) (lf 1035953267949748324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638576148511) (lf 7822320309438543102010) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305051) (lf 74773770272776) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 7010591500505180471332) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p42685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc8c452378e5a154291ac08b236d48ce073810103a548c644387c68f87018c04687c3241d19363268554a45f475c100522d886613ba03dc06300f546568ca80caa4570bc48af52298c9e080244bc915112d489e04982fd01cd1f7603180cb0fba244c3e38079000e091a193c32701cd18a63d48628a447018c9115225876a0e6a8cbc0cb232e0562911c07700121222910c3910831487e03782ff01cd4876262854ea43701ec90cd1b90401485e3228554a42b0dbc4135213807a0282907c52100c610cc907521180c6483e25c848aa417482c065520d91421542905c7e10f9601e23f3c7e7019548263228200a40f2044100520580c6056286cc64f21b1480e3e588a4a4031f740654247848e09528ffc06304e2010403a51fd878a10128fdc7cb109147e68ad807aa3ef018c02184cb00ed47d63278554a2df07548fa482780c6468446c882704a60054003916ea343018c3e787fb234146568ca8258a3eb1ea4204487591f221d28bac0cb22ea080241bc8d9106d22064848880a3e7090c8f8c20f05c1224643c8890a27b44f48e45191a322032a8f7c05905a647b6107823c8fbf1f7c06550d98196155486c87dca3d70c0c39a47eb807e018c07981b300ee1fac09751e9a37207e28f3c20d231547963d68d06a3c7083411e51e180c603ac04e807723bf1f2c3eb51dd8f6a314a8edc55f0c2e17728ecc61719e1454e0379152853f022c14f4853922e214a433c91710cd475e8cc8814a3ab22ac43c87daa35b023c08082d723591f063e088aaa3a70bfc131482d91fe20b20ffd17703fd47460bb8424a2a70bfc8a951b5866208948da51cf8622109a464c91711911f963f280ca915f245c45751cd86620d328e5c33107914726198834aa38f07b420c51c5866610041e447eb8fd624543e451c38a7e18fa40fc0ff103d47061da8418a37f0cc48da51bd877608f28bdc2a11067032c8bd88329063244c41851bb9212208a8dcc8150f9724243e551b780ca032c8cb815ea36b0d2c89883c890cb246c43251b381c610628cfc833233e0c5a429c85306951f5648a87d4a363457418b51af8d06458e3a5916311bd46b602c80b2a35724544195195a32a208a8d2c067234946463ee89130fa5207e047804f01651f0e44887c181961f0c3f347b9903e209c3dc87c10f8e223c8c851a98fc2032a8c8d19100f1222e484888aa34f209c46c888ea34b082c12a51a38866166c24747bf80ca1efa8d0c075000a055a18cc3190195467e48a8846a33b01940ab519ba32e032a3dfc7bf0195466648487f6a32f1fdc8cac9090fc11efe3df87e2a327032c39683198fca0c64426c7c110994646004848a8fe7244c3f9518f80ca0104079918d80ea456e065915b0f8d462e185806f0702098a402c8f910091fe644388108f7f1efc3fc8156a313098c1b38156a2d745ac40f518783be055a8c2c30b073d460e40f87b9108a0c528c0c913103d45fe1da842a9003245440047bb8faa1eec40981f8910f244c443517d819620048bdc9150fbd45e640881faa2ef032c8bad15b102106ae04881aaa2e71064180842aa2e31fe447c8824a2df055c03a916d8fe645ae48987c6a2d307e409791679026459648a87eaa2c7246c4804921836a24828b0c7c1104d091e41380cb0f821f9211fc23f0046091a0d7c091035d457e1058252835f045c0d7515d819621148adc9130fb9456655287ad154d455e06880d308314556037830b22a70834131515180de0c2c1068264a29f040c215514d804a452e01b823ca2932dbc3d78b6aa28f040c1955145812206ba8a1c789076a05a419f839c90c71d9c232860d0b0d1f163e28862a26344c44325141842e08643b0513f82d20e7a0ddc18d037544f6485913b922e214a89cc769066a0d7a89bc7830ec60edc3cc5135a1e200e242ec91b10b944ce3b385610c1e050c2c4513192362142897c767066e05241af512d8aba15f2481c32f049e0dca463c9030e9522c648688b09013231c48d8808a25704743b051298c161982893c8cd11ba21b2892c91b118d448e3b187969173246c45c51218f46198242ac90d10a9447e194832101cd44762af85dca2371d3c867511987e61e9288bc3070569445630184f90a2d444e2de91118ab615ea887c021006a11e2886c211041e0f8a168c20f05a20ad2885c5a90b4204822dbc43d0b6d44268848e4b096e391a884d0fd1c9e12ec7225107903e244c422510587d60f8a881c0d101aa18fa880c53b03e616a431d4871922621c287fc3f10f4943f626684b51c9143ee03884a50f0a128a87cc88d21ef23e43fc50f587d20cdc1ae50f381b6037c01c50f18422084c3b050ef80e214d425150ed8e6a1cf418190eb8a7e039a874c1150ae5439e304851aa1cb1d543ad85b28f371dfc3cd50e3806a10e421d815306ae1d82468c91311a14386304851c8f3b1d8c3ce50df80d6040c04150dd8a9e436e44390d99226228286bc137045e00e231ec3030e4516de04a853509fd16c62db87570b6118e631e80e30c7143562b5856d0ebe1d441ae90d3847608cc01c50d18ea2433e1f990cd8c221e92865c2150569238648b88e0a19318243d250c78d62430248cc91b1231431608f81a89917322c64c85bf1979322e2e185c91915430e2b285670071430610a830504d542fe2e185c5179542f62a4854d18e9) (q (ReplayFast.packedGroup 6 0x3ac07a8ec2a62b10cc25f931389164c469188078920b01942cd890521f2057a0abc04500ca03b498781570fe61f4a987c1b901394c361768404a6171da43b28242a613010c07a8291099601e2983c6730ded4c1617687e510e61012981c60b03a54c0602184b309164bfe9188076a5fb17fc30481a9004202d297dc04f01694be631a85690be94bde0f58117034d43162f790c4a5eb0184120823f006e053c23f526181aa19cc93052f38e4e1a6438752f186d64672977c09d252e07ea976c11d066e069a975c5690bfe18ac2fa52e9847e0fdc973c23f04820ce41af52e5886a16a493d52e381e2012428480a0a5c3069c0d5811f0be94b7e15c8209233d493e33d924ea5bb00d4089811509564b6e35386ad0ec14b6630787a4a5af184405b52d5888210fc3b052d387ee0d72419c08b05e60f1441952d1a2d60952967d1a708f14b362ae85daa5970cd41ae52c987e61092963c53b09554b1629288dca58701b40f880e6a58310843d252bfa3be027a95ec8ab0aa94aee2d48640a5731fcc8bc52b78cda1a3295ac6650d0d06461e281e103214ace20780e6a5631eec04e52af809e040c8d682d7016e107486652ad83ea43aa955c723255319cc37e52a78ac2218a952c6530a9d4a8e2178488a5431c5c073529f821e05ca94ec06108f14a6e34a84a4a53307ec04f92978faa204a94ad1a708f94a4e01e81b524a14a461b69186a51f095400c848aa51b14fc930528b872a0e343b0528985d61a6c394870ea1d70c3c87552878cda1bf2942c09d025e4a0e3f687d6a50319cc35d527fa2e2096293ec4cf0ca601ec8dc81faa4f714ec251527986620f1a93bc509013d49d601b8242a4e7194c0fd527182b245c412d401ba1ee006a937c43508f149b6267807aa4d743c412052698c9616540fd91d7a3ae0562933c59b02bd483646e920ca4cb15e40985263a21a08f2930c30f0e45497e21a84aaa34746ec8d1525d8b221a54255525b8c1a1e9292cc0d10831495e3e58078a45b14f421a84a4a43b10bc245521b8a7a039a909c4670a2d467e174919f05414846450854ea3d347a403b520583ae1eea1d0c09d07421f5a900c7cb00f547d63e2874aa3c310d423e43158f9e213418a51a7887610e43b051a383c614948d4519580ea45b48c3518f90ba21421d0c7cb00e90e661cc8759074143f68d3848a8fc301bc3f050e380c6486a3fbc0870fed091e0338246a1af019c8ca491b80be438a3e1c5290f851ee603487b8922f07648c74915828a435a489c0f72439243629291f492130bb418d4907811a48b2314c5330c51241629591a28fd7042c3f548ff810e47820abc1d902ad23f60ec920491f7148c90848f9810e484a47ac4cf21f901e6031807880eb018c03a407780c601da0c8c0890321094e03382528143021c05042a181160a820c9c089032506560448194891701a4245409d810e0272275c08d09d512260348488891f01a4247448d80d2123212bc06704ad096e033825a84ab019c12a425980ce09620afc06502bd0566032815882b701940ad415d80ca0572274c08d09d113b604684ec813f021c04f40a3810e028a151c08b054513be04684ee8f2f1d8c3cb48c7921a231a45dc90d11752186486886091c72434471483b922e20ea478c90911e1230648488c08fdb24243f648dd9226480244ac91311e921ee489889490df21ec437485b90f6216a421c87b108520be43d882e901f21ec40748cd91ba233245ac8dd1169227e46e889e901b2374406489d91fe2272472c8ff11c91ef648d87bc91d7246c475487990f223f246dc87911b5231643c88c4915721e4455488590f2221246cc8d911f523ce46c88f2903b236440e48d791f2235a461c8f91185205e47c881690ff245443f474b920e1d2a480c9050e951ef6480874a80371ef400d525181e6018c928522b80ce48aa8c3c10d00ca461a8e9c06f23a544be1f4912ea22f024c88b479b8ec61e6a168c09305a113fe04a84fe8177023c05d40b7811e02da347c7650d1d0d863b4836086c71da41b150c780de431a131c06f04c509ae037826a84cf01bc133426580de0992134c06f04d10ad604982b4a197024c86545898ece1622252c071094905ce0368172816b023c05a40b3811e02ca05cc08f01711a363b2868c8d271d9434946918eca1a422c7c7670b1d162e3b3858a8b0f1d9c2c3458d8ece1632041c06b01050d7e3b4835e86cb1da41b2435d8ed20d723ccc7630f31431604890c4835302440d441a78122069a0d6c0910359129e03884a6895301c425444a380e2128a92ac77f224543d63b490f4a1df10f4877525380a6437a860c06f21810b6e16d87a4a4a347a403a51fd856e47f290dc653099e486a927c6790071493642b883f91fe20fa203c31b0f5e101a0e6c3f105b9072e0e687a30395492e0bc84288f2f1e043cb524985da03e418a5247a3ae07e2922c7b7040147f61a4823c895701c4255515f8ad217ea43bd1a110e7236443b482385ee019c0f091fd1046457a413c36d104d208e411890910e5226e43c889a8fff244c3ff41578212055a921c03508fd49063298200a47f2f4c3d68bd4a47b00dc23f523b841a090291cc49b0b6920ce41982a2a32301ac02980828fc712b42aa40cb8fc6032a8c4c7b319cd1fde8c880a08fdf23e43f747e180c6032c03187e11212) (ReplayFast.packedGroup 6 0x35c06c84191d813b8e06c80cd06553b0649c8e9f8f4647424bac3bb084924b601782409257253c49543ff81ae00b40b9915f27e24fa406c897507fe24b420c80d7005a05cc8af89931f3e24e24bdc08f01260f1476081b71e4124e60478939129f4f9c77f81b71d3d24e6047809112550ffe33083fe925f1eb449b492b9dda3db21ffc0d7005a05cc4ba935727e24fa41ff892527ea063449743ff81ae00b40b9935702aa023c048892b02f20eec9fc818d125e1ed44e4897b0b9604ac72c8dd527ee3b8c01e80eb00ee0ffc90c492f811e02449fe8ef49257253c1fd842507de24bc49c892b28024fca49cc18d1272023c0488f6b1d1206e4775492f812224bc4e4897b031a04ac1d48eea929f1dc419987b5125e06341e4886910c20dd41d5894ea8030eac48f53ffa4a610aa9aac76926a94ff67ba81b91d2525d606b80d9083200b406b812302e6457c9f4815523a225d44c983ef12f24fdc7cfc40113d525d68e8802d01ae05dc9f893e902e6007c7cf8925031a0fc41f7815312ea15842c393fd075a24fa9fec967011e007c049802f01223a247c8809b057a4ffc4c54f9f82aa4fa49f891d127fa06340bb93e923a202441f789391f3e1e3c7d153ff9efe11bc122493987520eac49c53fd82460fbc49193f727f7100449b53f98f6a24ba8afc0950122457a9f9c5c91f3d23e601e807723be23e29f8d3f325924fc49f48155011e02441fd83f320d2072c091814127f21ed44ca53f9a7ee1ed44bd53f78ee20ccc1d4834d231e0dd29fac98d0b922652834c08f0122182c0e8504f8f5a267a7cfc09301223e7c82783c520d14fc61f993f0a7e7023c048817703954fc69f4802d01ae05cc899808f0122072c0e88123028205dc308860527ca27144f4899d13aa260c9f883a712c14fc62ae80950126473442c88b50afe11449f7d287140d4fa601680d702e64fbc0bb93e927ca26b29f4d3e9124e023c04893f103a2182c4d253f1a7d20fcc49353efa7d2249c047809103953a460dc81b31d214fa606b80d908324fa29f5c7a308554fa69f493eb27db0fbc21253eba7d2035c016817327ca26b44c4894107564fac9f649a58f6a26929f6c9771282007c017842507e225a411e82251f754fae4a0808f003e00bc048842507de0fc44bb8969047a089475781b51efd4fa64d883c1135926c63d689b09ddb3bb40dc8e8aa7cf06cc0da8e669d4f06dc75353e58f021e627e6cec7036a3f329f1c305042a09929f0d1f727bf45b48ce53dd85fe4f529edc05b016d2b8e5788ae3089a2b529ecc21b043a1d829ebc08b05d21f929eac20d04c94f4e34f848ca7a304348cb53cf811a14ac46e53cd85224ee481d53cb85ee07a48d453c981de03e46e34e4d8c96194c72653c78c8e189a9e2c101059e02da9e1c1ed07b2069a9e0c53d09514efe17e82cd277b083c15a53b9a77238bc13d902aa7773b3c0228f2ca7730a3c13a828d1c414ede3d693b698bb1b6c36a8c5ca76f1ecc68653b58d921b3c3618c56a7671ecc632c7ad18c94c460369310a76314142818e68a75f4bfc244531180e216c21bcc52309724c44246437186e21d0c1bc53ad807a4eae282809ea75312e424653a78bb213a29d2c6b104d54e8e07b8521232d49960259264a743024c18380e6a73f04240868e58a32f01948cb539d80c200e29cdc67527331e1c3b0539786460fc405582e0a72b14c434c848aa727039406a82650046020a9c8c72d06354e3e0f5811702e54de629a9378a33707648cd815ca71b0cd41fb835ea7170f6488b538985fe0caa9c3c101016d4e16205833d07b94e0e30880b103a54dee9bd9383156e1b645db53838dc61b54558537b977e2ad436e8bb4a6830c0420c53378a7e18f2994c6070cc14c9e3328682a35f156c2dd857c942f23ac46f4a1391c21a0a506c665235d27be0a0835e93cb05244e7c3bb06bd25fe30385868f071e0c3cc49318ad217da1dfc111034d0b1e16388cd077e27bc99b8660877f20340448087264e24c40de8123119a285c04683bf2682273c9b689e4858f285c42087af141a1cf4043808b06220c9416343bfa64e24c49948a130112021c0de812302564dec4bf8759077e4d4a993d32713de182c9948a130ec644629c0c56310c54dfe2b18586a6fb0c24168537ba652448c5095379887a12929bbc7470d0d120633882310d1d11de23b802509014dd621b8478a6e7216c1a553718eba1a429b7c62b0cb14db630085630b114dae19b83e2a6d322bc47086810e8a15ea9b3c5630b194d961dd8364a6c711bc2c653618f1216e29afc78907394d76234935b8ac2162a9acc75b0d1e1a34030843908f14d5e2b08588a6ab0fbc3d2535387de0d7a9a8c46f0d214d3e89891cca69b1e240b4839ca6970ab488253498cda1bda9a3c60309f217d29a2c78902d216ca9a1c67100714d0630c85de92db19c43378038864f158c2fa431f863e0c9a163c2c712d94cfe1f587a4a67b050c2c4533b907e21aa99cc12b03794cde044808d0bfe181c4f29325139d4cd61928426a6670ab437c53318cda1a3a997c2ad07b94cb61928738a6570cc41e653298f5a285a993c7b1142d4c962ae85e0a38f0c1c1ec91c6a647019c447888b22c246a40088254a643023429688dca63f008411e531d8c0617ea98dc05b01694c669708f3ca62f1f544444ec381ee))) (q (ReplayFast.packedGroup 6 0x1b749438a00935b1ecc1bd8799012a024c4d3c9610db24fba4d2d37311d1268646f877b049e23ac351499f811e024c4c4c23705c525a6492894f134e1ecc4b989ac92834b4403c4925924a25cc4d689a5124a25cc4d6898912820eac06c802f04c60dec4b4817701ae023c4a289c7124e268404d8e7b1d7a0dbc20c8ec6932f414476782bb20b124961bd8971124925ce1bd89718f32259e04a80930eaa1bf2492c967128a24944b9837b12e224d44e3817701b2035c04a808f012602444e2809b250e267c4cb89e8933f281c4e280d901ae023c018801f10c2275423f8419145611442008ed0932f063473c8e8906d61064745499587de0d724b3c9731ed20dec9f28966931b089c344496792ce276c3d889e092cf26344b3499183ae4a4a4c6c3f306f6036406b84190849259e2c8892506f605dc06d80d901ae00bc04889670c7626443bf826b083226344ca89970802457c0c68936932f41ac7a9836d207d26567d08f3d06da3e2a4c8c37b0f3126364c689e30c3e27f24c6c6170c3627aa4c5c02f04c5259e1bd85910f32036c06b809501221d5c32085fc924b24944ca87b1133d24964b9899d06f605dc06d80d7012a00c40488945124a28642eb818d27ca26444b386070f321dfc255899f0c86187c98c8fb10b2e3ea24b3c945124a06344b38095011e00c400f8093012226346fc86091316026c943899708fe37ca6fcd3e5128a24944b3899f031a175c06d80d7011e02444c886430c3e3a5404d8efb131528661bd80950122264c2ff85fb0eae1e624b9c973209d271e3048efa92e725cc7be8a19125e0dec0bb8095012602444e385fb0eb61bf24e3c7ad1df627ac4e3818d01b2023c01780910136098c6fc4a1992e61ed47be8e070c1217fc50c4df99d1239e41b68e829be711447464a198f5a24dc3d68a19031a27aa50cc7ad02ee036406b808f005e02441318419138e026c50c4de988a23b22480c8b51201372e308851a94471c5439b49ff9dfa3bac0da8e6487ff475c100437b87820dec1ff89b112e71eb44b949b18f66253c511497b8d0625e64728856929f0fc4776494d865e0d321ffc3c106f60ffc4d8494587e641a2491c7852471247e303935688433bdc0da8e5c87ff0f041bd8177011e024c0488f7d08420ffc491891f1d363de4430860d129a25140c6809b1d09248e01782b7003e46f449180d9005e098c0498fdb129e3fb413c8ff0929f02440498f7b01b200bc131841f129d248e06c802f04c6024c112897b124625e4708828b204125e6047809304e225e46f48dcb083e38946fc836f036a2492491c17b07763a6c491497b812602447c382731f2524fe3d6896487ff05dc1e0837b01b200bc15b80cd012a023c00f809312f6107c19592870df6090438a83ff078a24fc4ff89510d8625524ffc6d10dba27fa49fced3057a40221ffc2b7005e007c12080d904c6023c04883ff127e265c36e82271f090ffe50c82bd07fe3e0250cce791d060dbc745497b88421e8c06c80d71dd125e6138826d1c4510860bb83c106f63df4210494f929e3aac4924939a2764722210cf97011e024c0488421143224e46f9808f01220af415c8e8692730fbc20d842112f606344bc89391d3528661f7841b084225ec15b801f005e08f450c818d1d5625e449cc3c5127125ee15b801f005e08f406c8263011e024c492891f1246089450c894f078a3ac415d8ff492f30adc00f802f07de08f4210841b01b2098c7bc817b10c2264c4a6897b12f13bee04a808f0a353ba620c84269d37024c7748e9b036a06dc77d4e9b9dd2023c0498e6103663a6a755c08f01263aac0da8fb69f2f025404987a51f1f1d3c37e4f7d87e641a47a1c7b51c0f1eb44fe497b8126089450c894f078a3f8470382771fe9253e7f78f4306de3f6a430c095012218044bd437b82ee26b41bd8861126a06344f4894f0bfe3da24a7c9ad02ee0dec4308935031a27a44ce80d901ae025404780910bf6158c7bc8419145610044a74f79805a007c1dd815290c321843058f689e7715f41a68eff90b622da6f9ce85057e3e3a50cc08f012602447408f7b05763df24bdc5630bf521861f9808f012207421bdc86106f60e944b083bb236a260a430c37b133a0364017809110c2098c4b083ff044a0eec4c14861856e007c01791bc86f726744b8897b06f50ffe7bc836f1e750dee1f883a5011e024c1dd8983237e0884171417781b2035c9f493f107fe286420c802d01ae05cc0aa809102ee4f9449a899d06663bfc7cb83c910d2218449c81751be63f341bd827b12c13f363bb8a2a9f2f00b406b8173012a06344f492eb1ed327dc3d88a2a9dff023c0488fcd1f2d05de1e0893502ee24e250cd3e901ae00b40b983ff14313b0698582e294331e5c4ce897b880228aa1ffc3ff1d823bfc4bd8a189e4323943404a1987f60364066832b23a125ee9f493f107fe3b0479083fb012a024c74f897b14321bea4bdc0d7005a05cc0c6897a9433036401782630122413c20089651ed21c5450c5315844e4c9a8e8c7a3084d3da6368824f1f193ba6047809301223a147b481b91dd13bfe1ff8eff1f3f1ecc511c7ad144525ee8af8f9f12f5457e4f5840113253e7e04a92eb0c024fd420089fd0b92275a7b6c52926293c869fd89249d834fc4760892e9dff1e8c776c08f01260c941704ec187fe) (q (ReplayFast.packedGroup 6 0x94a97dc0ff25f550561078240a827158c2fb541183de0efaa07c67700715036218850309d14bc620c83e707c5491e17b836921ad0e8607583a09ff30e0c8e34f5b9eb609dc7fc50cd81e601d222ac04d098619fc22a4a4b83b2491c9784a438a6e17c431f4a4187ea4332517c67909ee1bda516ca2d145e29041148a42945f08941138a4a945b28b451b822b145d502e305940987f21e92a03c6b90d6a0e5c3c28172a80b0ab416e540385fe099296bc05b01653f6e34f8fda803b033c00e92d70165500630881d2a7fb18342c653fb8aba15ea988c0452621106e20d87a4a7f317c40d443d187a20b4241bc23d0d210a7e14f883727ad4fde0dc92b181da4ac274ac5730ec13a4e0dc81b31d25037e06f81231d294fd63ab875f07454fce0368182a7e3079c9f7c59b02b14fa69b68478a7cf1f3440b8202a7a3180c28d538584e249429c1c7d501393fe61388ff8a6fb06e4076809ea6eb183c9ab531183724a62751c04501da3a8a849c68d1c9b1d6c2c64e4980e201bc3c286ba944f0afc05047c18f82154a4ecc8b710b60d4a06fc0df0c2a01c432f8a2713b137f607a827705d623748cb87c7000a01d2513c07100d61af48848a27096a393a6f5cdeb2122134c8494deb8992132c8534de3897212cc25e90948d7b12f435e49d99bc21854988807100da01ac6fe8e471c9a37ac2ca89d8944f01c403591091ca51af625c84bf2165037e25686bd01be39246f184b9096612f49ba8a2721294dd633080dea6e7082c123536384564a4e1a991a592f21a226f1c6bd01be39242568071234a13242678de3211d469603884ad213e13146f190909e630bc48d24e4981be1af4256807100d639247238e450982378c71e4e4980d612b47248e4b095e378c7204e4980d612b425a84b11c7e378e3308a27805600742c2860908f127e672484b11c8527ce0ec820081bf289c06f89f30f5a27e26f0cde1099e13448534de1a13e134c85146bd80e201ac35e8de11e62134479946bd9bc612e435e5283902e08026f1c06b2526378a6f8c88d111643dc8d4800f02b1289e32280df144e4a0c6f8806b1c954c66335868ea62f1d6c3aa85b49c5f38bc710531385ee4852513c5cd0f62289a941cdf125064c4c2698071213d4c4e03890a2a50712f425f8df121651af625f8f368d731af43aa86b89ee318349ab4ea383724a0a747ce8f1ee206dc7514e8f837206cc747530d8fe64672980c5610c1a4d8a968c4f90ded37c696884d1099e37c4980519b86de0bdc8cd530180e2429a968cdf100e201ac96886531bf94b466f8806b00e2391a6f8c4b7097201ac25a8e529baf10cc2744dd583be4f426e3c15302f937166e28dd71b8606d46ea4dc59b8a371c0db8df09b8b06e40d98dc4a55308ac3445283813e4a0c098529380e201ac6f284b71bc1495e00c80072625458e33187bca14b140423f493b86da24ea850c6650d0141de1f89025864a10aa4c7c60326a9252e98b809e928712e425b8e5481bf037c4a5898f00e201bc0358e51208e429425c894304fe42e24a1c07100d613844a1494b92960e947a7c06d00d606124a5c07100de01b489b87970782495c81c879920ee3d3c3bf859712953f9621793009eb73f941419024931f037c4c749dd84da09c471649a5934a4c9a06fc9dd01be0374038806d0c824a4c31f49df865e08a433293270ef6458a4eec0df01ba1e04320498fa16201b47ad8071131e165c850498f80da01c42d889de929727744c7824f12954a4e2b485b4a4af037c06e93e50c81277e4ef87b113b138be1368e2ea4870fe49c152399bee09e46fd522184fe0a447e151d787ce109a8e8c6050f4946f67938ddd04fe3c628daceff2399457e13b82711fe5433611b937106b941ae33586baa0d317ac27f4ec18f423b02827c7cd111a12e4911503f8de61bd435a502183b64c323dcc7b904a93fd63ad875f043d3fc61f583de9fdf18140e94fed885e12c42444fe1840e3f6e17c82549f9b153c92b88a49f6f43cc2524fb18a7a12927d4cfcb04ee3f227cbc71f0ce61ad27c5c30b24413e1e2888f85886e13fa2f7c5ef22893e068a082629efb0fb48664f7b8bb206527bcc1df021a057a7a9c1e502124bc279ec4450ec13bf606780cd086e017c01c4efb8be216da776c2f104b53bae08d85a502e53ba630184f125f13b4e07f80829da311d402e86909d8f1bbc3b04eb187f207449818eab8222451274dc3e727093a56036806b02fd3a2e0378265005e039a743c3e70f4939ee2b08e258f121d82711c7410e863cea708c60b0cb9381e1d8938c9bf307440e78057016d37ce336928726fa1bda50cc66b0d19283e44f88e694031a3c346806126e927ae33682a70df1278e3c485ae93b70cec09e8362938b18642ed49ad87f202c417049a788ba11b401c49998042490a4b8c05b0175259e04a8093255125561bd897112aa03640178263124a253c1bd89671332256c50789a7143d259e3d98966934f0eac127903a92cf255406c802f04c625a406b8093012228544ce8961049e40847c683c5083241024aac925129e0dec4d389670f3226b44aa8a150d9a25824d6c95b141e1b4450f49558dc61b244aa49a7924a253c04a8093135a1dfc4e289a7012a024c36a86e3250e25424e2c095012627124d6c925129e0dec04a80930f3226b44e2ca1f12b6) (ReplayFast.packedGroup 6 0x2e3c5d885c7173d5066ab994190b9a2e22ab9cb8b0b962e6aa30c5370c8130deaba9461186e55caabcd56b07b955d6abd95792ae955ee6438c9b0b8a30e2abcc5bf0b96310aabbc4a30d7155d662885bd197d55ce64685c118792fde3b587710eda2fdaab8c2fd02020caaab7c3df07c2024cab5556d8122024c1f0556b86860d1401c53a3811a4e8aab4c1d301fe05faab3c671043d559607280d50655558e1ee86f10ec15586098916703f5557e3b287a4aabb0cb41a5555b8c1e050c2c755598286074aa57c5590e9252bc2c65557844a0d2aaaac6bb0d6e554e29e84a29efb1d947be5551a1e208f2a5dc55f2975553e02b80b2aa9b25e49934cb18c3232c2a7ec22b29f9552e66b87b119d155263c386770ec1551e02b81010165551630f8619197d2b061d483ad1581550e3b3860d1d0d550630f8cb8aa7f1d741ee553d8f5a293aa9dc05f08f554e63c28760aa6f25ec1a95535881e0f72a99c7a30c1606a41f155318aba156c65b552f8f6a33c2a96c3a70695540ea818a4eaa57319ca94c7b118a1549ea7994d2aa4b11449b455238e9a1d3c35a55218b3639caa8fc3c10f3954761148aa6aa37008c8e95519972e1eb45ca5517865e1dec3de53438d261a3c2399342aa2b0cbc1a5551392f20d4a8f5d1eb0e7954463c3839ea9ab53aca6a550f853a3a6aa86c785093616baa85c50b141e1a1aa84c7010e71541e02c80baaa0b0cbc1d4834aaa071eb45264f3d88863cf2a80cb6f0f622d72a7fd3190d721cec8849152a9fb08a454f54fb83b2465aa7cc7631d0d53de2df85c9197120de01b8025106d53d604d850aa9e71ed4a2954f18f5a2ee2a77c3110e7153b6115809b059153ae3da9458a9d3216c1a854e798ea1ec464254e59a121ec467754e387ce538619e840b07bd20de2228437106d537e02c80b4a31f0dcc8c7894ca9bb25e41a854db91ce23a442d88b506a21d242bf54d98e021cd2a2ed45d29af1ec43da8caea9ab2a6c3d88a8aa9a72f0c3d88bb0a9a31a3c3778734a99f08a499354cd99de16ec66154cb88a24442a64c7850d69531e2df8a78a98b44141ee81ed0351530e1878738a66b0fec5e2c3f1266920264049324869b47341a6832f1789530637386cf162952fe3c286bea97b0ea41d68ac2a977187c2ed4cb18c3632c2a5cd4b90f6e1ecc64d54b999321ed465554b7a96e1ebc3d68caaa96f32b43d98caea96752cca5ad4b50f5e1eb467c54b5a96633ec3d98cfca9671ec43db87b51a2152c60128242a95f048c1a654ad8ad600e2a55c6090cb952a62bf94a7916a239aa52c445086e1a32a51c56d007152863ad87550b5d527e2338a18a93b0e74a4dc1eb2933045c0d45497921644ec457834d0e9215f2a4ac22108921a4261bc5c30b9a30da4e2c55d1389524e01c834511eb15b43b046bd8d7a23d24ecc9d90afd524630f8cbaa41b03f4906548f90aa232a404c80926715236192873ca91714e439c542ba8560612a44c32305c944c699591312391521e030851ca90b11cca41c2390d21520654b812b195551fe3d687b3178151f65e187af177d51ee39c9479a8ca51de3d787b3178551d661087ad183d51ce1da8398a8e3171c2e48a60a8df171c2e48c58a8db27642c0546b97421eb45cf5469952e1eb454c54678f6e51965e087ad177d518e0888152a8c3171c2e485bb1889517e53a87ad14e5517664d87ad1939516e54594598f5a2a32a2bcbb128a71eb45d94d5fa8a6191c3298d5ea8ab17242dd8ba4a8a735743278db8a833171c2e48b8e9f9b03dc7e64eb18c163ac29e6c07327994bbe07692eea4d30774934527d81ee49f2419c1e11065438e07b90e28267012c099531181ee5062910c0ed2621413e07b904e904f09ec4134fa9a4423ea2a28c0fd27214f2e03393caa78f03cc0fd52f38a4a4f1a1bcc0f706f124160f38904a5bb14c4979515f8a7a4b723e1c0f70f8543ae04790ea944f011c5134deb84f6457a6f1cde31bd53dee0f18f7a9cf71d9c73d53d38a624f4a62ec6c318b949de0789276a5fb182c97e530f808a4c3a486c0fb1219242607c8908a89f14a4483462983d218a247fc03d11fd50ce10b9432a81b1484a064a4383de290aa26c1ef27f127be1fb89eea6fb01149be4f8b83e23e2a9c4c103271127961f789e4a8971b0499353a5861a4e92a1dc337287517be0f785ee87a30c1c1e8499f87ea267a703c1411c0d3b4e0278ed2a18b07bc86250cb860a432aa24c47b0b0d511e34f87b8a88b0224045932aa88714fca20c30901cd50fe11582c8a87b0834131543b87d20f7298ac6c7262950e617f8268a86f0a5c99388e1105504ce2bc8132a86b00cc0108242a8670df41335257841a099a12bd25704ad50c63ae86baa85f1d7c1cf51e380a6478aa16c33707d20f7aa15d29f030d1ee692b87b8a853081c1378252a84f14fc7bac1f50c7d3bb61058eec9d4f01740a94e939d263a9c7ba54258c0e1622a0fc6d7283d508e36b86cb0dc23402884c7870cd61ad235ec6bd221123d635e8e4f11ea394a6f0cb8d187604ac52e46bd8d7a3782a10d41f18b21b8c56c541f8dca1b8458c4ad388a2113c569541d994e114463e541b8d821b5c36a8c5ea76b31649da8c54874300f41d045ef823e17ba875c06b01fe43aaa0cc4cf0ca615528b8d17102b9292e08681b501da292aa0bc20705ee)))) (q (q (ReplayFast.packedGroup 6 0x1abc3b056d587e64c0ab69c55d0afd5ab63368a012d595b463c386baace31e1c8619670ad9f158c2b39144ad9b1a7456d49e393c61d7cb434cb7aa8a32dc66b56cb8ce21a3ab64c039033655ba223c56b088d56863c495a0ad8f406c729827120915b1611e96c3841a44fab60c33527355afe38c96a30e715af63158930ad77401c76782bd20a15ae602e823cad6f0fb47be56b5890e333ab59c85b12221e52b58c4630aca1632b57c7150df123d63c288f4ad5b59ec99856ab8122024c1f15697812a5a5ab54c1f507bd5a9eb2a8e24ad4b1ae4b1690eeac6f1b9c3678b20833b0674b1b4e258ad23892abbd62d2aed5a8e17e83030df15a8633693190e2a4efc37c569f94024d22b4dc2fd05695976336868f2d3259728a5c061229611e293bc04924ed00761f98765003a1e92ad4c75d042256a2b46c33706bd0076a46969b0c0a0074b4683f313de05041dd833b03961094b4ec1ed22895a36308860526625a7409f91ed2d195a7630286112d364cc41f9801d03964c7c8a281ed084e4efcb46531f80664c7ab4dd48d2b6619b4308860526625a348f6969980c21a32b4bc43700715a56577824f192d5a4e0ac9691801e2372b47c10902b15a3633686f90dfa1c5c41b84feacf30c9417241c9861e106200ed68d2cf2072411b805907e61d943d283f3011e184400e80b701a6034406a81012bee109c1d78418839359e41f9968903924d92b46d5b32cf31d941f992d92cf15a2e55c87ad156d59e6b3c96890c221a4c02d84790cde1a3aabec7ad2af959e6b4486050c22523402c823d0ce259e2b44c3f32abd59f622184feacf347bc02c823d006e59f437e54ad80da07c408d94ad02e556963b296790eca598cad2560181a25802b43c169227e4d7cb42c30b04c95186a3085faad0707040c356818a761292b3fc59b1ba959f605b80d509fd59ee33693490dfa083cb2f5679866a38920ccc1990bed59de3d88ad6aceb2b7c57b85c7162159ce3c39671acaa1d82b37cc610da22b82b36c4352cb538a6b2f93489bd738a47028deb1fbd59ae11291c8acd30e7cb33c11b0ec142d6b2a839a928742a44a190b4accb12dc2688e32acc71e2447a56618d1e1d741ae565f8dfa1c6415a413b827600e259dcb3d0b922ceab2ec66d0dfa47b4347565b86720cec01c5655867e5952b2ccb4116ba171c5a6565783e60612b26cb5f16b2185c5aa4e29ac9a38a2b2ac3410071594e1868264aca3415c84683c51f6537f60338dfcac9f1d042bd4cb78c3632da4edc9db06c60ce401c564d850609b470a56419c6e416413b903aac7f1e242b683410ec155f6b20963f2af9592e0b381f6a27f1e2489f5649983247245d04dcb8162372ab23c169073159160a08364ac871d7c1cd564198ce32bc2e38cfcac7f172c2e48c529803172c6004e29a04637ac714536182e24d82609cc110c3e304a9dcd3b905260a3c13e8e12ac7b044c08a8760ac0f2eec3668bbe8ed71dacb035633ac66408c13f8e289067082c419563b9622093c67a5639814e0742758c0e7014e3ac2b1bc5710bed58d63d68c28ac6709e41488e149efb182c3d241c790622042015c1c71efa00aa0e3c7650c0a3a1a015c2ad0cda1bf437c8539012a1d9427f802b055a0fe4b1892b307c2065c073831d05c2071c3d252b3881a4acab18c3f9014e0c8c170562f85fa0caa551c6dd154558b63c286b6a34b46941a5562b8f662feab14c8ab0aa1589e3b5876f199958960cf85fa87430afc1d056238e5a1f02b10cb6704562eeab0fc22b04522a92b0ec435094d586e3628d0aac331b6c36e86d515b9585e06f89baac2b242c3ca56138c2a3842b08c7870d6d57fe22895fe953b08a454e560f96d608ac5df560d98ce1ebc631560b99d258263d78ce4ac0f1dd43bb8bdeac0b0ef42125603912e228ab00c0d50c8557fe2278c32abfb113436f898cabf71eb467855f98b863222afbd11f085557d624f86b4a3631cc48d855f38f0a1d84a07c675281d57c62328516abdf0ed421255ed8b7e3302af5d54900712d4630f8b50abd31b7458955e788be1632af2c0370481578e4558818abc31b7455355df865e1ddc46355dd86220b0aaedc49b09b157662b586752a71575e2b5939aabab47542a7429f85d20a7aae9c6c30dba2c32ae8c29d0585573e77f857eab3b5674428551d84565472480c9010afd573606588d70c45572e0579400aa3b54745974cb58c32186c65a55c98fbe225ca0655c784560b24ae2d24d06a5570e11592a90592570642188e8ab7f093c35155bd88ca556aaddc5370c75486e038921aab7308aca8a4b87889e2e1aadbd2d509554fee22893fb2b6b529c34455b3866e27baad8ccd90f5a552aad7c5b30b6a14ec31f55ad8eb2448a79dc32f0aba3ceaad5c30d1f0156a634680610479569e06a8640ab47568c16155a58ad6434aad1c29d287527be1dd89eeab4315ac3b0559fa2ca2222aced1250bb954b619782252a59566e4d3868cab33112c88955978cd65632ac5c7852b15565624d84e0ab271c6c88f55918cd61a42ac7c3b52699563624d94c8ab17126c35d558985fa109aac3c89d116552563319494ab0b0ed420583ed0849560e011803708f14e663b2866b2731560614e8097059155fe2308690aafb32742e68c3eaaf70cbc3b88372aaeb0ea455f557399ae157464d5419a832) (q (ReplayFast.packedGroup 6 0x1d4436386dd0dbe1b6465389d113aa30f4bfe8caa928f1d943a7874d0ec61d9c3a8894715e2252457b86d50db61b0c57a8ad515e65ff624d97fb8b6a1ad42d781f30a7e1c74073873d02061382bfcc7650ece30ec24d8c9e99131d943b38c890dba2bb2bfbc79f0cc15cd60259734afeb1d9c3b48a79174604ac643515d81fa4572bf9c78707455fc633986f8afdf0ab41598240ab7f1decadf57edaefe50e439b5563a0763d441b7906ca18b0f6c8629562a5b31d9c1fc92d8afd70c2c7c057e9ac7a00e2bf3c05701755f9619c835cafc708dc98c57e18c1a11bc2c356e5adca00e2befc53f0a6e4c1ab54c1ef2d5140ae2b4967c9ffb093c19983729c5f3ff47178e0e9ffb40ac13b82711ff940ae7f5828320555f760ef81e31ec15f6e03180f505d2032abecc037005e00a401183ed2af15f5ebd2828306295f562b097d38f1205a42da57d18ece18043d2556182120764ab057cf8bfe182c0d456e1809e5b82be6c56126895f2e48f86072d5f017c2c3564388020ccc1e34f6b8ce65aba364d6430d9206dc7b55183857e03bc8c157c98ac2161abe3c715260d5f163d0879f039d590e0dc86c89d0706e40d98e82a88f0bdc12c52818eae590a7f9c08b01123e4a7b7c20d07223c1e18582629e0714c4a234f018b2e5c1a77cc0eb00f13a860ed80fb0fcd352614e8189078a0f8460b4d299a923a84694905904da40ea750cea1050a09cc8114ea19fe609e47ef4d499a920a3c144827d1fb93526694826f050240aa694cffd1fd609d4803458f8c1a163a693cd291a9206e46934d29836e06cc6944e8d9d1a06dc0d98ea09d1b3a340dc8f6e9dcf3b9c7354e9d9d3a397a77ad2810e45268e00f808292ef268c09589769de339c477a81b51e0d3bbe77781b51e013b9e78181b51de13a7677381b51df11b2674e81b31d111b0636497c516322c8c3608b1e96632c6455b822b15492c561128227176d1b26be397c9162e1b2458a4b2996522de41128b30965308a41138b28af931b0c36a8b1caf8f1b4436e86e319fd55460299550af8b5f1468286cd1a015f1636386d91a155f0e36f8d04a52f03b40dc937d252e080a4c5c98b01cd5f0613b8ebeaf7f0fbc1ac842aaf4b0104bd257bd852201eabddc04100ed24be4978934af731eb43d98a98af6f04340ac57b5821a064abd9c3f303a14f669ec82b4af6314dc2f88f84af5f07b41ec92e0af5b14dc7c257ab8bae06a221dc43b08f55ea69ec9116af4f0bb48ba57a5850601d2bd1c5970b9d5e86219852909155e7e01e8076ae3f5c7c100579d86660f22bcdc1ef034d5dd6030803908c65dd2bccc391070a10a2bcbc08b01123a128aec2ef22ba5142bcac1d9245e4672bc9c7b30f5e2a6abc8c2e906355e3e44287daaf1b014c3468242a4e703ec939578b842a0c14131578999d6327c2e48d00af0f14d421e84aaaf0b08fc91d8335075e0fbc02e835ea6474c8c24580130032091a952c4b525495e0e2998712af0313e498e577f861a09a2bbec12b12995dee0b48184a47b018491e8244aef35dbcb2a913eaeef14842a8577580c20912bb9c25f04795dc6b2d8039026e0d7abb6c3e906c50ece1d98782968b5db45a2576f8cea127c35d56c387620cd4b619750a71b05242c5414f829e4e32bb6c7ad168d5dae29b84fead831da4b6048d38c46064c40088d2aed3104421157678c1a1472bb2d08920ba3b6c88b82bb20a55d8e33986b6aec3522c38b86f6aebf1c5c37c575d8f461622badc41308515d561f79754aeb315b42da5757876a10a2baac3af25955d4e0309696aea30ec4b435127a24e1772ba7c5d91f115d3634f869b20f148de07e9236ae971cb407e82f50a42022418c520b80c6482aba4c23d282e445ab6cc03f021606cc07981932db201daba3d433095656dc01b838704cd5d160f385952d1d5d0e2978fecae83148c2cb8fecae7f14a42198488ae7b042c0eb8192843b0ad410e86f6ae77192c0ee93c6ae73045ca26573783be0562933c1e724cd5cd621784b12e6715e422957318cda1be2a09c6012825224e4578892ae5f076c8f4572da35e4732b95c94d235f3bfc8d7572981ea01e2b93c7cd00ed5c963399332ae47067cb90c3ed07bd4cf6307933ca3b706348ed51e981e647a2b8fd1b900ed5c763079118ae3711a4346571980de01b4b8bc75d0eaa0e7ab8aca170d494cbe1f5932e9c9b39343485713a6660ab4a9f571188d22862b87c6b12ca55c3612182412e170fd4b84c3352d7b0ec41af504f8a46413aa28c2ef28a159161fb9644ac4b1814b1255f18c1a57c2875c1f521d550161f59404944f03bc513530f81da4c3ab46c5ff2d790676302819ca82f0fa4b46537f8c024dfa8b7c2fb22dd466e033919aa60b076c9824df180ca37c287ec369282d3f6e34f90fd1fb55c1e0ec968eae0b13140218076ae0720943e68075000e09529d7d04f097243dc47e8017000a4eba6eac0891ba95c060299134adff0c8c18e80e6adfb238434456fb82564732b7cc3f50f495bde02f8478adeb0b3420f83e0a913029ca4456f38df2432c35f56f1ad460caab77c091012a17eab76c16f2dd716d4b4085b2add305bc1cf56e78a5617646eb56e5acaa598aa64c4a10e365322b71c7570eb20482b70c0ff016d5b7e33784630d195b760e5938f02f95b6e3ae875507395b6640087c8adaf) (ReplayFast.packedGroup 6 0xdde8768c870fea23b42bb8a3906ee5fdc0958a030ed2262c11489ca94071d8c32285c9131608a451e4377824605fc0b3832f12ba1d8c0c3812d025615e40368155074a28d432285c70b9251c44c596fd10be0ddc3bb8a9a86ef1d8c51e87650e9e1d343d087690ea20dd41bb83fb0492093c2138d6b14062a4a51ac12b150e296cbfb8a34950f1d8cbfb8a8a94b7048c0bf8167065e061c3b4895d025a04ac0368155074a1d943a7874d0f421d442e5877110a60dd41bb83fb0492093c21397f71ad62a1c52d8a03847e126ca5f8a032dfd28e6476879f1472172433097f4a1db048c3fa90a5876a061a507c50d141e1a22643cc8711d93ba616b823e9ad7345c6a8972f1ad5321e3b18c870b92327e3d88bfc99331d1c1a54c878f3e19846434c97a7ce01da646c2771e05321e3b189c997d61eb45f648ed82461fd40bf8763030e5fdc47689c90ece535a5ebc6531aa127260368155074a1d3c3a687a10ec61d9c3b487511392326c6438b9b2d1e059c0b485af17ae0cbc3b8885306ee0dd4124969507f652fc213853f223e52e2476d7f702461fd40bf806d02aa061c1d285770eca1e843b187670ed2120c6468c9f02ce05a44ae8db3193632545cd968f17ae1dc419788ed0942214c1ba83fb084e447c64e87af1931214e429885e91db325cb4a86650d4a0ddc3e2c7c511d9327e3b38db3190d3236bfb81230fea05fc3b187670b5232343da8c86946f03cc03b47f58fea5fdc51b47f582461e7c3d0857921da15dc6b0807f095a1d943b387f51b4636d426b865301f636ac2918203102a206444588ab193e42942a747f5836206e40d9879f0cc2020403f81230fea0e940c0806b0aee1e846da8d351a9e194c04780b325f6526c0f597f51dd25bfc21547f58aee1e7c3a687510fea15e46b08d971b4605e46a386611b6a5c1c0ec86532332205493981b114b65fd426b85b4a1db3b4c0e9866114b71d8c3b38769283204aca388a8b0b96296a3fac5771ac25fdc3fa968f0ca615dc6da47f58aee35848768d6902f2351408497070fea1ff48b288c52ffa3b4c6958045037204c2bfec4ad0b9e194c6b850ed8aee5fec2568d9702f2351cb8387fd118a43b2bfdc7690eca014c121820f047e1e84769925305c15fe644388bcad1f1d943b38769192a2bbc1148b9aab2748c4b9f49bb8f3e26ec07355698ec652caa37c30b08454d166d1806113a148ce10391f585d6095261cc7d526f9296e61c812b14b536ce6af8db31ab543b62e787b50ba13926443887c9b67192c3298db29bc3144423f4d858b525e1a4c5c7650ec6262c5474d7f8cca545a650c12b1729252e078973f0a0a252a64fd73f085a10dc24485231b5932260f2968e987703dcb824a398ec61da451c4ad58f3e18cc32d4ab382562982554c79f03ea196a51ccba50ec61d9c646812b14f528de3b1876728b9286e545812b193528463b487630ece50643b296590456328ca378cee93db01548f049d18eca1d9c8f049cd8f5e34224ddc6310cb1262e3b2876714da1724542495d8ea61e8434b49478e9a1d4403680710b691a5eb5581768aef1e7c3b185770d2e251c58085c90cc22bea4a3c763128e333cbfb87b1197d251e3cf87650b921b743308cb88d2f1d8c3b38c89191915de4a3857712ba172c2e4898b128e1d943b1876913762734095937b15621a5c3618ab2939b1d9451b86d50d8628ec34b8a3893972abc0958a3493772aa40958a3093171e7c330876515ae2c2c4c595d292bb15dc4a381230eca1d8c3b48ab712c22c644ae812b147a26ec3608b1f0d8a2b7c4e689cb0e9a1d4406a849721da16ba4e5c76312ba25848f589ed0e7926ee3b189470ed22adc0958a3d12ba2584091876513162b7ca0f89d11645262e091879f0e9e1d343d08751093616d42d786b50d76059c4e545778aee251c36386dd0dbe1b644dd81230e9a1d8c3b48751131647ac39a873d0d2e28545dd8a1102562a4c4e689ed092e280e29f85ae93db1e7c3d092328d2f1cd43a78e492b2a1c6c040869693171d943a7874d0ec61d4450d86c1093656542da85af0d6a1aec040816902ce14fc186898a939b1d343a88167139a16ca34bc74f0e9a1d4424d85b50d6a1aec0b481670d2d26ee09187630ed226ec5c789bd18be318c0958a6113a31e7c3d081d31da605fc0b387352b261cf24a4c71d0e6d1a5e38e898a8aef251c3cf87650ec615dc2e585c70cc233ba2bbc9470aee048c3cf87650e9e1d343d087630ed21d444a48bb718b204ac54789d10b6a16bc0aa81f302d21a5c35a86bb139714fc18689cb03a603fc27046978ec61d943b48bb717e20cbc1d386c11a025fb4127877b1afe0ddc34b91f493a31d8c3b2879f0ea2126c3608d010cc233bc4e893452fda2fc41278d850c96191c7e349d18ec61d945038a030b5227363cf87a12ad25f140f790ec9293251c091879f0eca1e843b387690b921b443718949139a16a44e88de103a63b4c0bf49d18da21d943b1876709365fdcbc449cd8f3e1d943b18767139a126c32c9788939b1e7c3b2865b189d25263cf87651292198462749498ea21d342d789490b69272e0368169131525260f9806d0f3e1d94270866119da27b404090ec928f1d943a7874d0ec61d9c3a889471292273465189cb0da21b9c3718c9f18765fe4bfd8ca092931d3c3a687630ece))) (q (ReplayFast.packedGroup 6 0x22cb7e581f8b2e04b28ffd1810f8e47fac0ec06108fd23e607588f8b037015c0a94de180b61d943b38de0b033140cbbb98179146225c275581580be054a6f0c4371bc1604e34e8d62aeef140cbbb58118f5230d2c07c08f2f8a0b8ac06c0f7099e1554c04d20300ed5a3e3b187670ed26034b4785bb0b862e7ab47d80d0ec61da4c04968eb01b1d943b1980d2d1e16fc6778229162160363b287630ece16ec2e1857695fb16fc57e580b8b2a04b2c04c5bf1761601e8ea8550b00b14cc48b49d180b62742bb1c7152ec5600e8cb8df12f83005c2444e059c0a401c81d82711c6d3816be0827f04e63812be0cfdf05163852b20d4392f163daa882d1051fd60a4c7005105850e0a247104ebba20a07b41ee4dcdac823aec6e682791b913aee13f82911d75590676297c11ba548e69dc96332c813ea60f785e7035537fe7d492391bfd52e6ad4823ea37b1d7437892f09bcb46f4a5c8de504ee3c72b4ac11d034d52e6b4a82791bb538be71798052972600c71798052972380ac02ce2f050a0a2c1398e12b00709e47004a4b9f5e422c8408f5d1fae292c76e580182065ffe02a8082adeb280423b4a0b8a1e1794bd6493f9aae24fa4b9c5612a7124fe4b98a0b0dba24fa505ca0b12e50dee1f88091076a5bd41bd57fd8ab616fc2be4ef1812a024c04883e107ca1e8c3af85fa9d273a4c77857f5a9061d7493a57c5803e00bc1214a0b8f5a282ab97c7ad13815bf617987bead2b09fc1488f18a9070f9cb55494f929e520aad6c7590eba1ad2286c09b0a194d1695586fa92e725cc9a254fd811e024c170442188423b927b2ce971eca06dc77b4973a26e25cc06b80d9226e024c0488ee92b5a4bc2a5cc27f05220a2c7ee534592c2024c6ab9345140d3a660db8e98a9330ed49f65483943e1ebc5154ee79d1e3b9aa38c3f105c150c63ac9430a8af397433f8e68a7cf19049b5c5ff0bf54d1636386d9142a3dac50f5275812a024c37e5251836a07ea8fdc88b091543b64488ea09dd3024c0488da49d83024c04883eb07c136961f383e09b43024c04883e926d5366e2b485fc9b1704e40b181829ad70fac167830107c607b40734d5b80720694ab74d598cda00d4156834526664a1c8828539034a13fa6abc093012a4a1a6aac4752905354e15683eb280a35361718d27820202d268ad0f5282e0174bf74c8d8f4210aa643c7650ed23ba25d7c3a508552eb63d68b909423348c5088db496ef193c0ee820096b70b2cae086869317262c5cf4a358972131451a4b2b89e61bda543d1fb28a1296e3a987a10126023cb5582e1124929264a7892494731eb45e04a35a68a36aa508c4b91b55272e106970e931711445ca495daf1658b2476c3ad07562dda3fac7530f4200bc049801f011e5aac76089248fd7125c2da47c598d21eb463546a581ee03d46c84577994608a457b4545952208a451f43778a6e0dc629f86f6825b1e7c330812d11da048c3fa817f0ec61da41b8816928aa2e8a1b8c1230fea05fc4ae87630ed223b409683770d4a1d9ca0c857900da15dc3cf87650f42151469183711316074cbe29243015a2abc5d181eb0506125c24996ff08fe363a2a2c8ed025a15142e489ca8a8b1da43b1812d0ece50643fa812302fe25740c388ed06ee1a94256822100da2ec45d28ab70f8a058c0b3827105061fac3298d551aa60c9418e8269177e1a542a247eb8f42356c6c88d810fd6107cbc58d4d14720b8a2a2c65301ee15146ac97bb24621232352c7650ec61da435285c9176e2adc1138b2c8d4b1d943b48635955e2eb41138b2a86ef048c3fa81870aee1d943b483b514221e7c33081230fea05fc0c3812d11da0ddc352863513971da43b194568c6b06c4091817f12ba1d8c0c387690af201b43a687a10ea21724a2a81670b5e272c69394990c6a5bfc2138ff905c1272e3b48763156e06c43b287c5139635b48d680590486363c1068a8693971da43b18ab703621d9402d86551aa246b41218d55041a09dc6a947c59a2a194c68f46a58af21d8c3b486a51492172452646a592ba1da4091879f0eca1e843b381d32f8a490c05380ad271e296c01f8d1d1a2e49d423f43778ed21d8c09687672832048c3fa88ed0af205fc2bb879f0f42348c01f837103620ddc0e943718ed204b409187f502fe23b42bb87630ece50644c58b7717621dc43b28bad090625740c3806d02aa0e943d097f51396059c24b849b2dfe2ebc213824f0cca0fec35287c506e1262e3b187691b6616a4a2a43778eca1d9cbe29243015a4e3c2d4849308fe2d6a096c8ed0af2048c3fa817f030e15dc3cf87650f421d9c095812d21da25741bb81d32f8a4e3cbfb898b146a490c05380ad14b616a45ad843508fd2d6e3b287691ada36846ab8d1d05ae090c0ee8d8f041a4944543c2771af9296e03687650e9a1e843b487510b5e296c6b68d571a3a366c8f782d7048603cc6c584271b1e083425e82e9255a35f46468da494b71d943d087670ed211fc23b8037095a090c6b5841f1ff20b7251ac7650ed2284611f8d76931705fcbe2938f03d6045c3d0879f03a625740c3806d0eca262c2138a391406172450884e10b5228d251cc79f0e9a1d4c3d087512dfe0b3c1ee91450c6a17d429a85ae931708843d0841f131628d48e382dc946b1d946d98a03a9fa2d6c1128b0a93171d3c7fc8a430df9) (q (ReplayFast.packedGroup 6 0x62c60f2806506de49c48d491b72376005412d5271801e004493848f7893e23da906c72d241962bec338e76b15b07640ed98a99cae0e4473353118d6239ac73a80e901aa034406980cd2622370cc4a8e6f1cb6398c39882e905720a1418b884f1156609473853118d6239ac73a80e9008212fc145807926221f1ac46c7311cdd4c4673793110a46149c73586b11ced4c4672d8e6f01d2035406880410d2a022c69293111cd612e41bc987b0b221f3440b988d018a0bcc17a8e671cee1aa435796671cae166c73992090c81599e1c881730232599ac46c063122e237472b81d703b639647338391271d4c4672d8e6f008239d4268987b0d2a1f1c3e891811156623472f86b11cee39d439393111ce1623610482f104e20952c27c1031b86010473780e901a2349406485210a4614942938e6d1cd639cc73b843d0b52554cbc384ad309e1ac41b3988d1cbe094c8b5d16b00f1485e0818dc31cb639bc07480d33152397c90b98ab04c9485e07481031b86396cc548e5f01a6485c73598ad04c9485e72d81031b86076404580631cde03a406a80d109724ebc2cd97bb0b2239cc3e387d10f962374455838905ea399c73b928d0e4a485c32058ad81d2040c6e18e6f1cb600dc06a84a5095a39c4bdd86530f9a205c4f958ab9a4a148429185251cda39ac73998372f0d62a60ec82f104e2209c98998a7b0923992c52c30b1a4a00cc08e98a50ec2598c3c2826ab14b00cc18586a904c9628e18898a181020412c4fc5a91ce5436629290d8b13b07d4379989ba7ce190a2f7c0710bdd625e413912b883e39922f7c3d90bde07d469298971cda43bc2f885a7228a1bd489558978a7607d49d098971ce1626621884eab12f03a40328521011a032c40b9240ad27229445091992d256256035810301cd4c0eb9c85f126060fb40d750a580e64292c49c7ad2a89623e1d28186ab6f076c17688dca16b1bcc730438981160bcc8d4437f86fe39bc0bc816900da148c29085271cd639b473b8095087a5e1c877988f0f0e1ac403f90b486ff370c0c383851cbe0dfc1c1c27f1ce90dfe6e1816906ce030428f8e711a4a061c1c4837f0706399c7378523099e39ac03d95b70f8e1a548c09446b123094c8b5807ab11f147c04a85230a4a149c7358e731cee10f425180812559623614382711cca0e1472f539da34e4e72c45c0fd095e2294bbb87311ce962261c88e5eb10f4a0c453588581a603543915883896e39d2c40c48b30ff1a7473a587d842a08341f882e2b03f149c73b481b805e083472e8a9f042a008c0418e750432135c348945705be487c734804d040a607c15b822d1036205c0ea8e6f1ce2396c07d9240b03f083410a80231cba2a7c0418e750432135c348945705be4e24c0f873485bf398472e8e6305be0ae4c3e4a9f84320854730822101aa040c73182df05722a7c26b8e750d22515cc3ec28515412a7e10a8e61057239c47378e5b0ca600dc69284a3306e197c73a8285153d54869569520b0f703dc03c5879918a174ac3bc0fd0e621552a8dd51b010561d68c38e58b0e710cc2188e6b1cd261c626b97fe848f019c3f3824711360064277537381164dcac37d7eb1cdd3c0e07e82f904ee12e4781586d81f20774c32586b8a4639bac34c0fd1cdd618ec348e6130c63cc2c34c53b03ea01ac692830727420f642f78e5b03b2395c2d481af25ee4e3c2f38395307e4f62944c69b04f23cc441488792512619e2938e6eb0cb1ca434d827905d66186c30801104aa618e41488790e1d6186175806730bf1f94c2ec8d90e1d616e739985983ba396ac2bce5b020a076c9568e669283000c0088940b0ab023429087dcb0a701ec6e158518b220562c27c1731dd6046496d5215a42a395ac26ce593097075c72d5847af163982bf5c88f1ce94bfe9f18e60a4c3243472d488f85de03f42918069096e4984a28828f04f20a147328e5f1cba479c72d8e6703b6223c9ca80130fce21e496e488f85de223c46c92dca4c30bbc422889525b9488e73884b51cdd3fe60bc8dc3097a39c27edce5b03aa075c0ee81db1cb239cc733938f02f216442d48dc31ce239ac25e8fdb11161f2c9114fdba71e168c2d58d2510923f6cbf58e5e9fb74e3c2d48ff91cc239ac0bc8dc31ce212f42c885a30b5602440368d251fb639dc18792ad0832107c1eb8e630ec209dc18d872524c13f6e7ed93d300124bfa7edc5310d3e082c04582f900ce3f6c24582771116398cc2391a91cb6076cc24c41f1ccd611e0798e5ab08b39d413e92f382f2399247bc2fb0a4e128c25285910b521a547398e710f5207a438892f311ae23dac21c7271cdd61069a791cab07f0fe405381d2b07b162499e83beb07760ec72084b9212960ee25784b31c953f0632986471f81607ec0f84130d625dfac1cd45d1e4b549c09594d493ff1b244ff4f1f9e1e3c7c15c8f24b06f16842d39140a33f03f48cf583596de2d7c2e48b4eb06754043d698318f6a2d7a75dc3eb1d75607ec0f86b12f0e0c3413491432e1d60be2d68760a6bf59549af417182e21e242d941998c0a066279ad82f1e6a141c737582f8a12140c736582d878a0a8ac0fd70f04321bf26a2cd731a8a35bcc0f8d36b05314f4c14582b8eca1da41068242b0535c3c35880370955609e0ec859702b960962918653096a1552c11c02509496086330968eadfb) (ReplayFast.packedGroup 6 0x83413282630f0e0e3c0b5939c85bf2b2472d82df1cad1026292920a85bf370c10c80f305be39dc810820d1cba010403a87c70fe610240ea81ed26224e7c0ac42df9b8603cc10c81d530ce0b7c5658003000a01043df8e5d05de0bd42048e63082e3982565c21905be03cc0ea8acb00ea003c9ef4acb80c608640ea80f305be46548c68e5905f607b47334ac9912a0f9672d821901c60384131978b042e206c7308e6b2342395c738859723ee07d40f78e671cb20f941e28ac90c66195456551f784325e2c0708263042e038c40d8e6b2342395c73885971cb639cc2d8864b0cbe2bea8d0ce6103e207ac0f981671cce39641f28e731ce20f142c98ac8843303848d08e57043247dca1e8e5d02f262ec73251f7a342059472b51a1a34247da924c7fd112212328fbd78b1cc2022c0708263004609a403280d10432020c72d84ad23ee1ac4c028e751cee39c47378e6705ea149c39380fb0ca64af475051f781c2098c01180d10432020c2568e5b2f16398404582690d2a07547358e710b2e39bc07d8523091a600c44682f321ee399c0ac81ed273d46860aa88948433086473a50c78656398a10ccdc301c20a2c1498e5d1cca50f41c283811cae086472d502181c2099473a970f1cd6098c1b3869503aa39c425d81651cae165c0ae87fd112261ac24649cb8b36123216fc70106ce034407082632f1609a41068e611cba022c17a89cb280e0b7c6e149cb86ce5e2c73082f501160384131802303aa038c06884090106206c2568e6b1ce214c42cb98cd300521ce0098e61091e1a549f144099cea08666e180f301c2086473b840910e60a2c72e943d27ba272c1b386951cd612fcc678e7303de39648c387fd21ee22443e68077001223ec73748738812086473b8dc301e6399c0ea80e100c621cc1b391531cba0104bbf82632f1601d435882051cc21f1c3e58e6b05e60e24418852f1ce607bcc168e5890e7370c07981d510e63974020919500ea39643e381ef0fe639cc0ae88778b2a39c2439c2191cee370c07989cb1cd612fcc67807b1ce61f1c0f787f330e9102610c8e771b8603cc73381d501c6038473182ed052210241b391a110e62134810924906360f0c15b872521961c8c73086b1078a39ac72c98cf03de39ca204cdc30522399c17680f3287a397402097d70572398486390c11cd61a543798f6d1cd908666e180f31cce075407098cb043239640f78e730f5221dc7318729052210244848367109250f43e597a51cb921de6e180f3043239640f78e730a66632c0ea80e101ba035c0318d2510ee0a2c1498e5d1cca0834a1e98cf27ba0d9c1c3837d1cd61aac3b0811f273a39a48fb93e12d221f1a43bce730a6621dc1b391531cba245e48b916faf16022c73048779cce39cc07981d5234221cc8b7440981e60a4443b8408b19f03cc2cd852f275e39ba3f0c2cd0655086638087e10432085437c47e1b196370cc33810d0112075407087e0b19703846e180bf05ea0bec1778e611cce398c10a81f103da395c72c84171cba0104145919525130d9c1314417a2a6105c9df471180e224fc07393a106160c047308e5f2512398a30ec2f904fe147c29d85350e2239cc7378e6d09a203dcc2a861d0aa9601612f8d250d621acc73b82df1cea45046e198051cae07c47755805841a3974020828b042a398417a808b061600bc014940701ce147c29d8e731cde079c26880f72415501e0fa8e5b300a39ca16fc215041a0c2c33b802f0046020ca038e6b0932135c73a92c30d22515c0c0841f05bd501e0118083095a08547308e7705ea097c33b80330d2a120c29898cb091a633c72b81f1280d633e72d81d91be2633607d8e6eb19700cc2c896cd1cae54862cb8e70a6230854730820d1cba00bc01498cb0d624c44a908e6ab1970854730820d1cba164401b802f00525bf4735859b1ce64ab490b8104b1930854730820d1cba164401b802f00520bd473b96f5255a39cc2cd8e6b0d625bf629e84aaadeb0bd473b82e91cc64c4490b56cd83e205ca12bc36700e601a429180f72dfa1f1c3e5888723025bd4b668e5704ae397c1c093e31cce630c7304257897e09fc34e8256ad9b01ccb7e87c7110e5bd425f8483070a397c270827f2d995bf625c80f72f7a01ecbdd8e6304fe397472f820d22a60e14b7e8e56adeb370c25c80f70d2a23ec00480770fa222ac9078e6d0a4612347f28e69090639c42708e5b254a164c2808e732f5a19cc9b696f4b18f076472d58c58a6e39cab7ec0f705fe12dc49f806f0a460d9c1c0838706fa0ec41328e670d2a07947f28e692dfa3974bdd87c7110e1fcc47d801723395bf60f28d25273a018411e8107059a5bf473058c383ca0e2244ac3b503011c3607d9827304a22ac3fe464d87ea44e21bcc52300821344c3d87d111561f1c44a888701ee193473b87270d3215541bc920f1cda14dc739861b0e191936291804109a261ec3e888ab01ee14fc739872f0c992dde07b8b76b18301bc1c78761234e046c8618572b1331484c4c58bf8e4e39d23fcc7f913e562f61c88424b1770a2473a58b98866122a93fd27f02b962de25684cb094a10d473458b58d2a62ce737985d860a398404582ff1cc60c3473b806505ce03f4293872d30bd23de73b872d0a4e03f434a82e701ca164424d88f71cae01940f298b11cbe0c14730985d27ad))))) (q (q (q (ReplayFast.packedGroup 6 0x55ac8b682f91cee00cc0618d250de2200c73988070ada524c2d58120900f62742b886429007397c1788e6105f239dc3798e6d05ee399c88b83d91cb20f0c1758e63018600b4173916d312a370c72d8e6f0192031408380350c9e17647bd8803100e1f2c44d88db09de188c00484330b2239acaa984ad146d445e72f82eb1cc6030c01682e722da0bdc733802701ce0bc473080330646445a8b6ce5f1cde0bc473082eb1cc60bdc73382f91cee02fc17381070186349429f8e7322da10641b383411cb6107c378864f2cd20e54bca8e56a2db0be473b85391cda14f473584330a7e39cc73782f11cc20bdc73380c9020e0f0c1ec8e591ef6200c4459883310143666e184cf0c8e43647318e75043245b4bdd807b1cba09fc9ee8e5ea2db14d429282190fa222ac2aa87250e4e45b286ccdc3099e191c29282191cea5ef4901987690f3149c7368f351b0a10c4c0b482983ba436230ec69b05f209fc12a8829115621e430e51ff8cee1c0401b8033018634948ff8e5702e63bac250878509364504abb51ff8a4e086434a8065318e47fc72f82151cc239d404582f50e4e617a8ffd8c70432081401780c305f249fc045808d1cc239b417e820f0a6a3974c4a8dc304e247fc12a527f85f201942938219040a46a48dd825b24530db41b798a6a33f019403398891cad45c60f287cb00ca08641c48e610f8e055400788dd05ee397c44a978a91f70794032821921c645c43e387cb110e1fcc0ae919d0b22003c00b90b51cee60a4735852311f60e2434a92fea2e3086406ec0dd00ed438e0f280650432000c00480050082467472e87fd23324f74448869511f639ac3588e77216b149c17d91a89fdb09dcb944df1912239a425686530432212c73580690a4660942178fed0e4a1cb424585931cee1a5473986f3251a3984733808b03b65e9a425c4ad0ca6212c73985251bab61dc73a484b887a01c425686530432349473a84e30e6261dc2ab85270a0239dc37785b710961bcc95b85ed1cba39840298dd52dfa1ab496d90f12cb65e326eac0530e6201c469285a72d4e5c048788761274a0cec1228e5f056e09e4105919e9b0b08647368f350a42153a425c071062239d449f884b30ae3752425ce75050a24fc11084ad00e2135c73494571096399cc5192ac90971cc4329821912122124425884f11e2205c45586eb13e6155c34a8e571b0a3cd26eacdc30506438a618c53d01860c0cc4a893f1ce930b617a82a088ab37c424442739cea09cc21e8e6d086a39a42168e6f0a323cd42908e6f0986086472d8e710ca6153c452888108aa39749298e630e621cf461842738a76396cb4084a30b2216a47388e5704e6397c3588e771cea24fc5648e6f0bdf149c2f74ac981860b9c1778ac88bdf076403282190ca61c9c26696930aa909ce73a8c2d1cde14ec72d80c3127e09cc2f782e705d62b26c4a8e628bdf5a0434a853b094616442d48e5703b22b24733821926e6375473085ef1cb130b67378e5b0a76128c2d48e5703b216842c896810d2a01ac0618d250192149c2908e771cda4b6c04a8e7504e62b2473392ad061e49fc1b3841900fa55aa564c36f22e2511a139c27304f239749298e6281872b246e180c3095a39bc0688e712ffe13047344ac9818639bc06ec4d11ce9030e73880dd1cbe39bc06185251ce607d473381f31cae0dbc72d81ef273e08640b5c6532f29030e73781d51cb6030c73381f103da07d472b939f1ce6193c738859502b21ff445588c5121a1ecc2e940c39cde08640b580c31cb6037472f806703aa0bdc06588171592395c0f992291ce52b2606e8e5f00ce39bc10c80c303aa0bdc8d491bb06de096c00a87be818739bc10c80dd1cbe02240618e5903d607b40f78e571cce39cc43b98b08813486403d421981f6396a0b5c695043239ac73780dd1cbe05ac6e18e5b0812135c73a8e691ce21a6c3298e77257a08647358e6f01ba397c03381d515925e1c2c88c2d0196237446b88a10a9e14042db85d70c6e188c7394c2d81ba397c17890b4959339bc7368f350862605c2a744099cb608647358e6f01ba397c07184a509524de421a843f0b2239b428c808d2762059c72b919b1cce07b40fa8e590bfa39cc2ec8c2c82d7102406e8e5f05ee09441268e67204205aa204c0dd1cbe39c473a827f1592000c20452bd8116023473086f31cd9468603b8009091508668d08218a3ef12bc95142199cde086472b8e5b03e639cc3278e710cbe12d42c981671885468673785230432395c0f58e590112075406e8e5f00ce396c07d81f11cce0bdc8d4888b03e639cc07180e1095a43643928e710b2612349e986950e4639da10cce711cb639bc0ea80fb0ca648bc10c43e5902a080210cc0dd1cbe609c10c83e4a2db18f473b5021a2da01ea564c0dd1cbe09fc5648e7309a601ec3e387cb0fe64f2c73381f103da395c72c8595273e5cda204c0dd1cbe019c0ea918d011239640f581ed08112b2e33986f30d6d2b2606e8e5f03aa07cc0fa8e572626399a204d2151ccd0f961b78e6685bf1344204421983aa07c40f681f51cae4e7c9f78e7282d707c40f698751cad037616f80dd1b8605941f240dd81ba0b7c72d80f300c607cc73981f11cce08640ea80750f9605acbc58e610712105e2928e6e82d7059416f40dd85be038406e80d71a4a01040218e5d1cd2) (q (ReplayFast.packedGroup 6 0xe5473182ff1cbe019c12381171cb2022440187e5274a46843ef47e5822e396400c83951cc60c0473382fd1cc20f1417f8e5f0416200c9f743958032039408d8119006a00cc69283951cbe1f9473592ff095605bc13347e5822e396412380890fca370c0318531100a45747374805852239d23f2c019072a397c185831124950e56c33824707291c4e3968e6e872b61a4c328e74848f045cc2640199cb60e5473b9867022e39640eb8805072a39dc01680270186091c07380e924fe397c033808910061f9446c80190e2520161ca8e7724fe491c72f4019822e39640eb8089100600b401380c3048e039c074927f1cbe019c3f388ab100a39ac00c8e6d072a39dc08c8035100e1a543819787094a442c2568e73121a39ba403d27f1cbe019c08b8e590112200c01680270186091c07380e90fca23641ca8e770e1e610c73a4805872a39dca23802d004e030c12380e701d249fc72f81171cb2200c34f853121ad00661ca8e770a5a00b401380c3048e039c07480191cce49fc72f8067022e396404481191006041c4038e6b100a05bc88584191ce60f0c0f1917d1ef520164038e6b072a39dc29684e5288e00b401380c3048e039c07480191cce49fc72f81171cb2046c4018107006a12ac34a8805313639ca403c3951cee49fc72f869f24450e56a23802d004e030c12380e701d20064733927f1cbe019c08b8e590112046c08c8803006a3494abb8e6d2c520e549ef87610de246f4730836702de082c9158821237646ac44b91a90546063ca494395848e58a439187251a4a030c08b81190236006473395771cda511c016802701ce03a472c8803020e0e5496e84190786447c731831b108e20047bd8e730b56201ab14cd250186045c08c811b0032399cabb8e6d0d2a4b6c9118e6aaaef1bbc37992dd0ec1488ea23802d004e030c12380e701d249fc72f81171cb2200c29490d7b096488c991480580ce02240f190d701960d9c402841907863deaa49c67309de5bf42198e6aa88f00b4123927f1cbe4e7e9f38e74a5bb0e5497849078f5e18922a4cdc304f609dc73284ed883e398a123d1a1022e3964c25851f24fe397c03381171cb2022440187e50fce236444d82471cee13b429a8e6b1cde4b7473a44ed822e396404488030a3e49fc72f80670fce226c1238e6d1cee147c044880300ce1f9c44d91a90f96222c3f288d9269213b42ec8e730a7639ac737869f08661c3c245854909d513b628f8035004213bc2768433086214047358e6908f612b426b8dc31cea20ce13f807a848f147c29e853f0a7239ac73988331cd9006693f8e5f00ce045c72c80891006078400c91a1048e147c29e853f0a721f9c7358e731cda226c419c5d9120d091e00c91a1022e39640f0927f1cbe022408d8119100600b40618d2510661a5496d8e6b1cea4f9ca148e61273e1bcc7398e6d0a5e176412354299006082c1e28f31280f20849f7d1ab05454f9e061827904fe398cc4a8dc2a73f1bc437987610f0a4f9ca0348338032468408b8e5924fe397c08d8119006a4f7c41993ef1cd920ce01a8019273e4f2c73591a1022e3964044880303c249fc72f80670232046c9ef87e7113610cc03380c31a4a13bc2eb94070ec21bc441954078b56190a9cfc0192342045c72c80891006078493f8e5f00ce00d408c811b27be1f9c44d939f100a041c6928e73280e39b42ec8f7b078a3984378876109de10cc73585ad2df9501e72c93ef80ce1bcc419c8331cc14f7e69293df1ce614bc2958e6b1cda4f86b7e86ef305d4f7e9e593d3b0d639aa9e5c5a92df94e7e00c91a1022e39640f0927f1cbe019c044811b0232200c69280cb082e39cc73785230a4239ac73685a925b65e1a00cc0192343086473740199cee4e7c0b181171cb2022440181e124fe397c03393a50fca236400c8e732342491e34d8e74a3431ea44019782803349fc72f8067022e3964044880303c24e948d4888b0fca458401a92c71cd61a7c8d08e6506d2491c12d942930de09ec00c8e5d1cc6370c24584ad24a5468693f8e5f0d3e019c08b8e590112200c0f091a90f96222c0bc8ff92342370a9d2c119022e14cc298852d1ce639ac736910b2f0d4e7e73b927f1cbe019c08b939f0f0a619c34a8e771cb2078404488030fca032c46c88170e261ea473997df03c2030c32086450402396a9cfc11b023234943398760a4ff058493f52ff8d561acc3b0480385ce00cc4018263273e39dc97f8e6b1006032408380c31a4a0d9c1a093a50d2a1aa438f91171cea598c08d85711cae190c73992670ffa22444e584b71cdd4e9640182e7006609929cfc80305ce00cc38093d310060b9c019826305ea398437a82fb1cce1c0497f880305ce00cc1c986b504c94bfe4018d2525fe39b49888e7705f64e7c7335311806a00cc9d286b10dde0d04988539f85ce200c01982631cde4bfc736853505ea398437a88030192031405f8107006a34941b3834107220e4cb3187611cae128c2b8919d095a16dc3fe98bf0a0258a297fc80305ce00cc27292ff06824e7c733839127964f4e9838264a79700d435896fd0ada6294090539f8682200c01a8d2505f60bcc73b8e610d621bc4988d6632df94bfe40182e724ff00cc131516d82be43e4b9f4905920a395a88bc6a92dad200e72f82f11cc20bdc733911707b200d401680270042) (ReplayFast.packedGroup 6 0x22448d091b7011602340098e611cda123c34a826b0dea0e4c3b041959cce037473581070032395c0ca92670ffa22448cc815f1cbe079c2cd8065100646848db838910e506560af8e5f06ce006472b81e70066099cc5a826282bf006472b815f06de0654733415f81ba39ac0af8e770d3e006472b81e70b36200c08391a124e246da0cac1951cc6006472b836d2255057e00c8e5703ce0374735859b1006041c8d0815e832b006472b81e701ba39ac2cd8803020e61a40658e7702bf4af48cb40cb81ba61bc735402781ba39ac00c8e57100602241238e6330d2009c739852f2cfd009e06e8e6b30d6032c733802d048e398c2f78027018661a43ee80e70032395c0ef8089031201944018107006a00843ef880102be0d9c20c83c32ad6065409085d704e5057e1238e6330d2057a065c2471cc6032c72f80191cae0dbc3894247848e39dc0658e5f0032395c0ef808901ba39ac4018107005a030c18191a10fba62546e18e6f104e148c73283950f7d1f761238e770032395c0ef808901ba39ac03288030a3e14e429f87e71cda39cc73788910866166cc4184888e2761a40af80dd27a517bec3482471cee032c72f80191cae0374735830f1cce0dbcc35815e848f468406e8e6b048e101ec378e62848f006472b80cb1cbe48a4123439586de6122123c0dd048e39aa065c03301960e54c3494031cc50e560c480cb080e00cc1ca815e880f03747358019004e00b401980c30a3e14c42978e771ce60c3413580e7068204842b882738ada5802123c53102bf006472b808903be041c40187be81970374735986b003203740c4815f061a46843548e5703be022473580651006041c01a8021004e00b401980c31a4a032c87b840724ce3de473985910a7e190c2b8967304c5057eb7195ad0d6a1d6c09040dd8032395cc6380191cae03742f78e5f06da39941b78e6709da006472b82731b86091c0af86951006041c01a986904ee1c4c29e970321ee05642c884a3095a25043ee47139006091c0af869504e6370c13b8e770ff61c4c73b47fbb0d261822f7c2731b86091c0af80dd06ce006472b806500661ac48e9978b04c639dc73a8e631cc20c2c39498690522399c0f293d7109a5e42139c15f0d2a03741b380191cae00cc72d81d904e6399c1b78e5f3166098a139c2730032395c72d81d9048e057c013802d018612640408e6f1cea039c10c830f06020c2c73b8e6330ca397a139c019006a0084139808301aa128c87d856d0b65091e12385ef1ccd091e0af80dd0032395c1b782468bdf17bc6e1851f004e00b406187fb01ce0c3cc5747fb810209cc3f2ce6f0a4a39ca2f7c5ef0a3e03741b3802d0066030c3f280d31cea0a4413f8e63243e397a3f2c263100d17be2f780c1018e147c0af86950032395c4018107006a01ec25684a30b22056487b9703048f091c72f45ef80e6147c06e80191cae1f1c8c08e6f0a4239b43f28e5f1cea0dbc1b6827f0bde399c732841f020917be0af869501ba006472b802701860dbc7988e67274239820afce6f0032395cc63803502be12ac00c85ef1b86086425284ad0b22395c401810702b21fec9d190f71cda1f343f2807b100f0e0c72f45ef806a057c2558e71094a12b42c880191cae200c083802d09ae396c73a8e6903b2194c2f781591cee1ff461888ab1cc6212c6c247fb806a057c25284ad0956164400c8e571006041c0ac919721ee000cb93415f8032395c40181070a3e14ec29a8e731cda39bc0f3808d0432465c00c8e570a7621dc73940dd81ba14ec73980191cae147c0f38e6f0432041c40185351cda02343df40dd9cde00d40af84a50d2a128c4018219108e39cc73882731b8637c440384cf1cc61fec87b80dd22c21f3472f8077000e096a6f8c03502be128c738880721ee133c3e68870908f086401a815f094a1a54251856d0b22006472b8803020e34940f38525236e02249388e591cbe047497f415f895a057c87b87cd1be2370c4238e5f01ba398c438d8692f7a39d23f2cd250a4e4c4473b40dd8066037417f87e4908f37c46e1815f21ee1f343fd9161095a200c43888471cc6030406e4df182be1ff445584ad005a135c72d8e6f1cd239c43298d851be2398c06e8c31303d211e25688030706211c03c487184ee3fb4423c00704a5057e00c8e57318e057a403c0191cae041c2c8815a82bf006472b81072339037600c8e5700ca200c083803501ba0bfc18082fd1cbe399c73081e50116057c8d091a881bb006472b8803020e009c01680c301ce62540748e6f1b86396c0ec919d0f7e43dc00187cd01b91f96c338e770d620992203c0332511057e8cc91bb02be4974776439586ce099a123c6b1315d00664018107006a349408b8119023639640448019048e0e5473b8303061e0c241868e631cce398472f9869078a019c3f284071cd64f2c73993e11cda3dec295917c880f00641ca8e770606398c1868e5f108e045c72c830f1cce0c2473083c530d2091c401880724560da473281791b863fe403d87c70f9e21c44268406908f09dc13a92f31b85201e00c83951cee0c3472f81171cb20c3c73383091cc20f141058803280d1f9600c83951cee0c3472f83091cc20c0c731830f1cce045c72c86951cea09e4a14439580320e5473182fd05fe398472f87e51042201c34a8f31308a0e0c6e148078032))) (q (ReplayFast.packedGroup 6 0x1ac061830d2efe4f8cb2993d5315a39840118e5d080a039c04184ad1cde61f421f87250e62431a21fce5b04b639dc737853f1ce6193c10c851f310e1552202c08b062e39ac0348e7501d2040c7318e6f05d20ae4142852323610c5e12d8e77062e10142998e5d087e397c54f9652887f39d412d8e771862398c7378731087d14ce2028e7504b639dc6188e63062e39bc39880d327aa397c21fc2eb04f210fc454884d10ed10fe2028e7504b639dc6188e63062e39bc39898690a7a10fc04084a48a5b627c72b44059cea096c73b8c311cc639bc3989869127e01ac00c86950d62397c1758279080a212442791bb1156095410282071cba014c220c039087f10d421e8e691cda130cbbb440584b639dc6188e631cea1ac472f827905d639bc3988876862f096c73b8c311cc614f473a893f1cb601ac06180e705ce0c34184830f1cbe3984733827904160c5c34a825523762124c468908862f396c12d8e77061e399c0ed83091cc2022c6188e631cea0c3472f827900ce0b9cc348e6f0e62242442488452376237491585210a4a0dbc7368e731cae10f49e5425b9cea24fc035801904b61a5434d86991cbe39ac73782190a4e1c9c18b8e5d00a608349ea803901a610b421a843d080a39a473684ad30310c5e73a825b0d3239ac34d8e5f0d2a0c5c0698a9f04c90c5e73a825b0d2a1a647358e6f0e4e149c10c869b1cbe4f8c73082f5127e396c0618405095a135c7348e710ca6155443c88a90a6a213490f8e63050a0ae418b440581064e4cc11425b9cde39c420282c704b639ac73a84b70e4e08642988069127e396cc1288a51156222c245848d086616442c985971cda39cc72b863b0a6e2b243f3440584b639ac73a888f1cc6040c25b8727043214c4380893f1cb6030c35c921f1ce26094452888b091612342198593318a39b212dce7504b6035429a8e6f1cda1014731843f0932494cbff8e690a324ec4ac89457098630ba21fc25b1cea39bc3938e5b0a7639cc32794d90cbe33ca202c25b0a6a39b40468e5b0a7639cc0ee8e6f0c9e39d439382190a3e0354380831105de1cec2028b1d12ae12643e097ff276110161888e6f01aa039473a8279050a397c72e87dd0932464212dce75127e01ac00c8d25080a096c7318279050a0a3c72f8e5d1cca014c1068039086a10fc220978d06aa4bfc3b082670f125d1a12dc4051cea24fc5648e5b00d6030c0819227312a487c73083011cbe022c10598451cce019c72b81db06de39bc12d8219237642d2202ce75127e030c2028e5f0a5a398c081921e8a5b101472f881b1cb614b473381db1cde149c73a872906221c04737873b12b2255c8ae452d9cea1ca418887011cb60c2c1318e6f0e7662b48cf852712b24572202ce75127e2b2472d84051ce607744128e670a5a398cc34872910462422296c4051ce6396c0ee85331cea24fc564806b0186040c913852d1cc120962998e75127e396c061986d1cc60c04c4a44059cea24fc5648e5b080a031c0ed81d71cce3964c219862880b39d42028e6330d2619cc32482380ce39d449f806b0032212442291bb264209547f08e6d040a397421e80530071101673a893f159201ac0618103244e625473083011cce10141b4836f1cca05e472b44059e62209443a8821112e040c202452da3424dca202c0190186208c2028e59078645142eb85f11cda14b4c3984ee90ef61a418d487385d6148c25b869d30ee229444591bb251d115629181d9096a165c22a80133005115625a845490e314e418198948c77396c06181dd03ae39cc72c8537260617c431d484b9cb6194c738445583b2165c22a4847a24210aa403c523095e4872401ce5b0a4614fc73998830c9e37523fdce6b1cbe0bac10c851f2fd639dc29f8e7331066164c3f93228fbb398c398986904ca083410a8e5d1cc20a1496f47138dea39cc292821927ba397402087130a7a39dc73a84d105161c9c03c87d1115615543238e708e27101c0618e8a8deb030c29d86f505fe101c74546f59ce2133c29d8d251cc61bd425585910b5260dc72b88710f8e1fcc133826506ce0c2c0ae81e51ccd1bd673884cf043200dc2168435087a39a473685212ca639dc39698188bdf030c203921e891f0a4c73a4407a8724f7472e80411cb639bc03180e901a662b41ca8e65050e01d43e5826527c662ac7308389242e62a21cac367070a0e0472b88fb1ccd09ce0208a371cb509ae13b98692401091e72b81e5242906560ed820082bf268cc4a40dd80d64fca065c2ff04c60e4444a402783ba4f3a00cc0dd1cd661ac72d80271cee4af48d081950032395c401810729f5009e0af8e73004e46840ca80dd1cd6006472b8803020e00b406180cb1cc639bc72d81d9275e370cc4a85371cda02348cb4027832a009c72f80dd1cd6006472b88032342091c73b869f3162399c1808406848f06540138e5f0032395c4018107061e0c247338e6103ca0dbc91a41958032395c06e95211cd5009e72d819502be39cc1828e610116200c17f8e6330d2006472b80650616399c0f287e71136009c46e881101ca041c061919703ca1644904863a804f009c72c80dd1cd6175c2f8944f1cd9065600c8033112a098a0afc03302be397c0ca830b2512057c72f81950616006472b81e701ba39ac2cd80271cb2047c08e8803020e00cc69292670ffa) (q (ReplayFast.packedGroup 6 0x1b473580710432030c1238315094a4e8407384a31cce0c2447b43158026370c031821930d20b7c72f82eb00da39ac29a8e6d04ee14ec73993cf108a39bc29e93911ced0a8e737818f00da39ac10c82df1cbe0bac0098dc304ee61a4031808b26e646a434a87cb041639a421a82471f62457473b42478026370c10c82df1cbe12b4135420b80861314c3d418f9cde105c739821905be397c17598690026370c13b818f048e399c0368e6b00e2149c2908e771cda0254956418f80da39ac00c80c306fe05cc2d487e480db39bc241821905be397c17580131b8609dcc3480c31e061fec25c85231cee063c73080930612039c0368e57318e2474220418f85be397c0098dc3043209dc175852309723c0c73b84830ff6082c18a8e67061e1274c638e572586024404a8e591cda10cc135883511320a8c0c784ee896f179c0d4449d85be397c04585230026370c25c821905d609dcc34844180c647e218ac2df1cbe082c04585230026370c25c821905d609dcc34806323f2148c0098dc30972086416f8e5f05d609dcc34989103ca395c10c82df1cbe0bacc34836706d2127216fc2df096e0c3473b82191cde1cb418880131b8639d439d829109a22b7216fc4b7061a39dc10c8e6f0e5a149c1828e6101160c2c73382e701b201bcc3480131b86006406184ad062a397410685ef2fd639ac73a82df1ce61bd434a849b04c205cc72b81e530b90b7e0098dc300c600640f482df11ba00ec45084408bdf004c6e1880504310c560208283057201e618a8078896f39bc03782190622030c73a893f01ce1f740098dc31cea134410c873105220c4425b8e6b0d62126439d8adc896f1a540098dc309a20864c34888f1cee14e4736920f11221f44bde42199cc6086473a449d9fb6399217ec2fd0fc110febc5915305c5101625c987a862f131479a843130f61f1c12dc87b09d508b61388207008261ec116881d0f9d08660098dc3127e086434a8405087e086449f80c30d361a7473b8e6b04af0c0c90d42198026370c10c806f1cbe09fc4a9821904ae096a17cc04122d5095e3c3807100de50c4036839f1cd6004c6e182571cdd096e10c806f0026370c72f827f00da395c12d893b1cc9096e10c841f0026370c0378e5f04fe01b48d08e6705ee091a10cc93f0026370c00c80c31a4a086412d827f05160a4c2028e5f1cba399490f9153041a0e1c8f3851f06fa46849ce8e6909960be47f28e6a85f339a47338e770a7614d424c8e730a323cd4c08425b843239dc0098dc30186096c72f8317244e39848d08f3123021f1c03d80131b86134c738425b84b6086473b893f0186487c24e8e6b2b5a39bc0098dc3097e24fc00c8d2505f239748a9820d0f0e4e747348807008622443e8987a893b006429d849d1cde39cc25b803b21e6097c8ff44b78026370c73784d10e4e61ec3e888ab24c1096e49f80131b86096c21fce5f0bde0bfc9ee8e5d05f239ac3898e6e86f3450413242f98026370c1bc8e6e84b7086473b80131b86030c17c8317244e39848d08f3123021f1c21f8e6b0a62096a21fc0131b8662dc0099852862f0be40098dc30a3e468412d8e6b0a7614d47378e731cda1c9c26898550c3a078c0f4820b1cb2399c73083d9277e081c72e425b897e1ee210cc93f0026370c06183031cde039c10c84d10a7a14e47358e6d241e22443e88317080a3db40208e5d27ba096c72f44058026370c13f828b1cbe4f7472e4317927e39bc0098dc30a7239b429e8e6b241e22443e8853f1ce6134410c825b1cbe1abc03b80131b8600646928005008601047348e5d22a608349ce8367071e241212dc0131066370a009c4050d2a004c12d843f1cc5096e7378013080a1a5418b8e6b04b639dc73a893f00d6030c29184b70e6218ec18680e70a72200c73688a50a6710cc8fd4013880a1a5418b8e6b04b639dc73a893f00d6006469280d30206398c7378523096e14cc72f86af00260a141478e5d1cca014ca1e820d06fa00e488b939d085a110c734848b1cda222cc454013880a096c73b85331cbe1abc3548e750206398c7378731062e39ac25b85230d2a396c0618d250026395c4259877114a22a4445884d091a24242c896671ccd004e2998e5f1cea040c7318e6f0e620c5c73584b70a4603a4202869500d2396c035801903b21f04c3b88a511522284445884d0916201c2468909002610cc7348e6711ba39b402a98c92d2d1f06202825b1cee14cc72f86a91cde040c73180e901aa1a5418b8e6b1cea396c0618d250c8a193c73987c105d20bb47308e672f16509c1c58e250c811f060ec84b70a4601a43e0888711ba004c24547c18e6212dc47787b50dd914ce18b8e6b1cea39bc0818e6301aa034c49f93e70f81101618b8e6b1cea24fc2028e5f0a66034c06a810327ce398c73787c1909621ca299c3171cd639d42028e5f0d3a096c73b893f1cb601ac06185330c76398c18188711cde039c7368523096e14fc2198e730916436c486463b9cbe0c5c73a893f00d6030c13c863b01ce1fec737463b9cea09e418b8e6b0d3a096c73b8e5b06120c3c7308e671e62441c4844533862e39ac73a84051cbe1a7421f988d1cc510fe18b8e6b04b639dc73a893f1cb601ac061830310e239bc0738e6d0432148c25b853f086639cc24581dd0c9e4a0c446440584b639dc73a893f1cb6) (ReplayFast.packedGroup 6 0x97cbaa87fb0ad6127c2da47fb87621f843ee47e58cea57d23f0c05d00a6060a3eec039026e5c323e0c335076244fa3dcc3ad16111c4e24d906a8e230cd433595a526311bd630b8ccc8c7732cc30d8cd28c4f335465a8ce68c3b0f9c21245ef8f0e0e722f3c7a3084915260f795ba8a5b0c9421144efb076131472344ed87e60f9c0d3443ba69210ec37b427380de09ca24ec5612fc1123e09591b50b01110623184750b0a276a20bc6030729101e160924d06950e563b496f8870711942c7438188d2162c3ad868c86ff1fb4098436f8566269c95b431b8b7e532a18bc13524850c56af48cf085bf07d43204259855a1bf2128c4f90df909363ae87550735091e0808059016e433c8d6418f87e6109a067c0fb2589032e8a9820d27ba5e1450c8061047a030e1f7970880eb4ed462e941b18c501b602d969680331c8c29c86fc802714449ed401180260d9c1268e5f019e395c008806d031e454c72e96f5308d004e009806d020a093472f8011019e395c03680751cce006473096f50195006603a8e67049a397c12380cf1cae004c6e1806d01d20064061821504a239648ca803b008239748f382cd2e9101d60368e6f049a397c12380cf1cae004c6e180110192031407490e300ea1f1c8b8930c84a30f649e1938b228a1814c1f424d8022006406182eb05ee0bc47318e671cc2093472c83d927864514302841d03a509360678e57049a39940368e6f048e004c6e180e9252243dc3e68258849b004417b8e6705d613b2123c0110026370c1238e5f05d60bdc13d98a71cc5091e00880131b86091c73382ed1cc639bc18a8395091e3992123c01305be370a008c013048e004406380cf1cae01b407480d501a603340098dc31cde093472f88271cca107c733939f26250936c358e6b0026370c29285271ce639dc35886f48023004c6e18011049a397c12882df85be0e04732828d050e398c065ce5d041a032a16fc0131b86455416f426b866e5db2128c0cf1cae631c008824d1cbe09440678e5700da03a40098dc300c6463400280410f7e39741b3826a84a301b400c80c3011602340448e611cda396410a83d927864e2c8a285eb307d093612680cf1cae01b407482511cc60c5c3e687cf102e213472d831b03b2491218bc24d00da03a40098dc300ea0dbc001831686df033cc638e56862f0944731824d019e395c03680e901aa004c6e1806311ba46a48c68dfd0f8e46ec003859100f6095425684870d2a12a473542518022033c72b806d01d2004c6e18e5b03b2625a126c01100261522008c0cf1cae01b407480131b86399c0f28011049a397a008c0cf1cae004c6e180111cc6396c12891531cba245c18ac0131b86454c16fce5d051639d2008c2510026370c008828304ee0c5472e820d1cbd004603680e90026370c0678e571cce079400893131cbd004612880131b8600440208e5d04d70834036825381a6098a008c0cf1cae399c0f280131b86018c03680e9231a094473380cf1cae01b4069808b00060044730826b1cba083c18a82df0f8e4604129943d1cbd094e1b78252862b01b406980131b8609dc1318e5e85bf01b4074801300ea370a135c251019e395c73380131b860a0c1358e5f06de24f2135d16f04a3399c1288e5f1cde004c036826b020909ce106939c84d7004c6e180cf1cae0d9c47d4251819e395c73381e500da03a40098dc3049b0e0c98942198c9e189a067c21902d2063c10c806d0026370c0678e5f080e1e1413540cf80da396c10c82731cd616a473981dd1cde149473886530026370c267865f019e03a4031824d05be126c56b8bcb136a094216fcb0d17ce0b1c128c24b11b909360368e5b1cde08641398e6b1ce2194c2d4865f1ce6033c07480131b86018c34a90d91cda009c1268251157d09ce06788871cde08642c880131b8612e4291987f091909ae067888700da063c73782190b22034c0098dc31a4a101c8a986951cba3e048e985a5040a39acc2793a8819f39c410c806d0026370c0c7826b1cbe101c3c287c71cde03a406780cd0032349426782732e0a39747349153041a0e3c9ce426b8f8e004c6e1838300da39bc07480131b8609669368e70848f0414036418f831e398a10cc0131b86006406190a502e5063e009806d06220412036c06d1cd6091c0c7853b30b5063e0368e6b0026370c10c82df1cbe09dc123818f1cae079473381df1cb2024403881e71ce64ab473b8e6f150e0c520c7c26b1cde063c0368e6b04320b7c72f82eb0026370c13b8019018605cc1b383150f8e46041298259000e1a54bc3925f1cda0c5c734431584d639bc0368e6b0026370c10c82df1cbe09dcc34820b00f639a425682a3886a128a135c2a31cce091c0368e6b00e2030c1358e5703be079c72c8e7301224ab473b87111ce909ae737818f00da39ac16f8e5f0432004c6e185a91ce239cc267864704d622946ea42a3848e01b473581e503d214b2123ce6f031e01b4735807104320b7c72f82eb0026370c13b986901860a8c7308093048e39a402184c50416482c3e7808d109a39b429a80e70612514473b4247854639840498e6f031e01b4735807104320b7c72f82eb0026370c13b986900c6030c21a82472352023473685352742039c73383091cee0c5434a88f7128212b4877431585be397c92382c6848f0a8c73080931cde)))) (q (q (ReplayFast.packedGroup 6 0x72c0e986052d3943e687c9140a6cb1d841af811527394d7e04582e923514b5e304873d0a36040448051138eb21d7435b49018a364b5c28b48938256156c228890089ab16f4889889309a94c8e29c8f84a6275f843ad9350a61b15842c397d5261a5f3295ec16903024af4019856d0226248cb43531188ce4ada986c4352d014c162b093572faa48a421a8586a607595401c867b1cf54bfe29c84fea5e74b740bf52df94ea172c53152dd806a00940a952c594b20d4a95ec16903025dec0288152a5575a0498b52a1886a5f52948c4812b35449e0c6855d224d4a269448814a24f449cbce528fb0f21ff28c2c6c12ca12e1606c9655230929665c28a5902563062944d199228149fe8879814a30b1e248c2935ea4e315844bf526d82d2248a933c0ed014149863ae837897031d741a0959a94ab305452a812b170149760b19316a4a30bdc179901ea49b2c9c3d88b109dff3bfc1a84df38cda1a3c5008df2a4971ecc65e524782325b32571cae30bf549163d68cc0a46f1ec466752358ed61df45fe522b996e33a2914c139028e00e28a2c1d72289488e0eb96d8957f010c55f49cb8a5e272a22ac0fb08a9487607d982492e71d9c4b9521b81165f6a90bc0f52f7948562939236a4270fcca44517d84ee45f26ebc5291bad482e2819898896f134425b51f78a4647da167c2cf2ae11f963c287e4a413040ca8d520180a648ea438c09510e147fe30695e6a3f703acbcf41cd864a073277cc03d1df147e63c2976ea387164cba151c183665cf287ec26f21f946ee1da975a864f180419351b7810e5e5a8dac5612f9506be0f581aea36301acb8051a587da5b228d0c3412cd1467e3bf86b6a32b03e4982518d869254728c1c5ff2a6545f618893cca2f70fc4b3c5171875255ea8b7c33f2a9145ae36d94c098833104626861b1891459e877851aa2c31bdc37e853d288145761f3956e8a9317c42a4513580ba44d28a2c0ed24a145060ef97b6a257099c132836705ce1efa123c2d7048d424629585030c9e5034b018912872f05a41cb98c0896f0104145987a838707bc08881c3096d423e20e87a49c8b1d5ca174e3d8e361264a7f44ef89de60ec25e84b5096238fa277c4ef1c7a13242608e449c7b423c2678e3c89df13bc848510b8c12484a185c30b04d13c8633286c30b7e3c82883c14926ad3ff63bd8ffca1c709949ee96caa1b70ca439e4a43864a290cb3c4f219e42444286cc83f05950a66368824f0531435e1f997d0a18f0fccaf750a5828e11ac2c5509f84be087a812c45b0b0d3fe624d87850ac216ba7f2c6652b7d3c8679088b29fc3182433044ef89de427a296c3f10a59160609585809fb71a0c4bc8e669f87339c0c68a989f7309b48c14f7b87625dc40a29138976b08941138bb49e6b04641a34f038cda0074745c4670d1939de37e86f71ceb0c243914e738c1a161a738c08b22f539be315865e9cdb4c7c7534e6b8cd654e2734c2b3043d399e19883509ccb544ca254e6384521b1caa6835286f30e741cf830b06f139861ae87590f31397eb70817c9cbb0cd4ad24e5b88160cf49a64e598282061a3f0c169229a1f84b2a96c49caf5b0cbaa4e478092114cbc7809e993308ac470913b19321a0a707c2510eb65e02702c3b927c937f612686b69a4b447c0c74a43a3e608fa44cd24f0df921e643c889880533494330853f061e34940fa97b307e600a452180912bee470c0cf91c09487349429f8a430cc20b7a521cdfd0ea600a418781f51a4a5ecc1f980910a7e5fdc52191c32556067c8e3917f083e5bfc865913e9bfb349488c4dfb964637de3d68b249beb1ecc6f8c7af164d37563c694b28053349401497b2928f1d4c1da913e80530fcc69281f50a7e00a432189470f4900a6038806f00520fcc0fa830f0be2067c20c83b508565c64b68928d064a597a6e1c523275d36160ec81fa9a4b1814305942699ff1d741a0833f2b3533ce33287790e95334e19891a499671d94a4296a698bb0fbcb0249a58d862692573c0712cd92b8e0d381ad03de17d2569cad315c62b9a618c033006e560c9a1847c971311445c44ae395c62b4c2258ad895a72b4c5714be7825651b258ec3bb13292c361dd94168183173c45e88c1110e205424480c7018207ea564c52f0c96164c24497f90b9d2afe2648a9fae7646e451b4a87a4e6459c9324a2f8a564e9a509c1d100ae073a4dac6310cbd268e1fa83bb204925661f582ad1ab200aca624957866a5b04af5495389261e242b0876708d6135cb2a8d8b227e450401c494187e25f4249ec111035124ee02b80b4923b08a436e9536922f1b4458949098f6a31da482c29d1d363082220c7a308824dc41b148fb8ae215bc86948f78ed2596c3b048ef8dfa0b8c29c8f86913732dc67e48799c0a09f4882407580ea508c43c86db0d9e33fa43cd42310f2341244cce05220a09ec1378e0e911f18bc0cc48798cfa508cb0d4877806e0ad41848a2e8d0b08a4342835290eb19ec128487390e621d46fd82711f8521d6141826d1bed21ce7dc8df504ee3ed2427c03300420902426cacb1ed5212e15683eb05c52126be38f6b0b6e40fa422c7152e4920ce38c92a0904f284c415482587ea596c1b1482388a21a02238c47127f920761f7936490371c5439a480587de5d5402e970890070fe40e7468592f21a123fdc1690f82) (q (ReplayFast.packedGroup 6 0xe4c25684d70146004c1828053305601ac5c089a70a62046cb394531934e1174b2986a90d2a0c342918069095a3d647a68f4b2c7e01bc05f808d317203f41748f3f111646a40ea97dd091b14fc321415b8146014c106815b06320e4c25684d70146004c18291550852495c34a820d04c60b9c8aa852300d205e47a08f591eaa023487698b88727028c24683932f165fc492b439381460834029815b82b64f8c1c9448d886e014c035820d2d2e0254c15830d287a59549ef846728810c66051915301960b541da81811ede1092182d0a3214e3ccc7ab8f6f1faa422407d865303b6080440988190faa22ac18280cb05ae0adc9878eda860b3f5407d9799041a454c131905d061a42ac0b5c5270e5a1552009c0a309ae12b4106801302d65e2c8a9826322aa495c1868fd50d2a0194298852306323f642cb848d111614cc7918f27060a3cba299cc891fa10c6629187fd2332224418c8597091914c679b90b3211642dc2cb8c890a6249221c9d7312e190c66032906520ae4234182c0fd318502fe22e8091134e047cb394013895a135c05f801302d70554051889482b7028ca18401381f60764032820d2f16454c131915524ae034c173830d0d2a445c0ad90a720ae423485d852301161cb485a831911160adc15d892100263b7a0adc0fb03b20194329845520a642ac045852722ee27ca05fc1d90146135c1068f372166428c0848597017e5e2c8a9826320aa4184173830d011603e48cb8531216d02fe25684d7214642cc2cb80a31e6e3c043fe88912e7e42b4029806b041a5a5c1a0982b2e1a119c81f93df2e61028e106805328a20c140aa80a30682044405f817b026e04d47b182432d0a119c97d8a4a817f028c0888107006a00b40ad830503b251441b384d7041a014c035919d2332205405f90a71f56194c939914503623b6c40f80ff127624542338242817f041c0ec80fb02220d04029820d0a463d8c9f18ff32255028e035820d2ea60c14a28836702b6135c2568053305614cc1c99443012203649ea869502d6028c85190ad0a5224a2051c0bf011e0214048830528a20d9c0ad84d701f617bc3df82b7014502fe06c93d50d2a023c048830528a20d9c0ad84d7095a02fc064892921461c3415b85ee9253248444690f7304e461c7d94921891a62e42cb90ae8e1b02fc051cedb213a3eac28281b5240a028a2f7c0d927aa0244182945106ce056c26b920123c60caca4f81410e4a17bc38686531f560434bca45ef811e024476f90af1f6614140da892882d701ac029820d305651441c9944301b24f540428093012205ecba9815b060a07640aa836709ae12b42f7833506b605046d0839d07f653f4900949f124225ac07d87bf02d60ba4832905f1f2a165c086916c82d705ac826496b811e5d9476d909d0a0a25aa0b5c0f91f26415c086816a9243023c049809127223b744908fae8f7f076429184550f7e04347d945ef847a090ca7e971107f260521c9d45100a644dc0bd806b041a5d4c0ad830503b20554032836709ae1d643c383930bde4f8c132965301b20384173873b134e00e491d824308b20adc760814125f60efc52591b7222e464ca23852308aa46148ca5193a156414c84e974b1f55445ea27905c8a67014cc15820d00d60334069946d28850c16a28815b09ae12b41828175222e076c1fd8053305608340358f5d1eae4aac7a6852301f64f740bd86950f0e5b6cb1e975304023d642998814a22f014cc15820d00d605d47ae8f571eaa4aac7a685232d0a0e4c1c592af0d2a39f47b19753273a3d6404898b91e7e223440b91449ec7045409b939904850c16a28815b09ae12b4029982b041a01ac07c830502ea3d747ab8f550a4601a4b42839307161a549af8111022a3cfc9cc91170112075c91d8f63056e0bbc8c9535f80d203e4ba9939d1eb2024404998b91e7e3d2c44581d726bd0c160ba84d71eae05ec7ae815b05da076c07c945100a660ac106806b00d2148c182945728db1e1c9ea545783b60fec07c92ab2db658f4a218201010a56dc4084305860a05d47a592ab011645d2a28d15322aa05ec214544fa0c211548325447a1161154846415b82f6056c8a991550851056e7ec84d71faa05d47a0859702f63f5c291805330560834035815b1eef500cb42842882b70d9c25686950f0e123444690f71ef2056c7bb81070122510e9ce89a706ae090aa18d43128830834029970ca863442426b8a18a85f0fc421545efa7ba05d42f74ec1841a014c0358ec107d650ecabc83dd048600d4337833d2522094a866c287219950a608a8ea6a1d3160c87454239d4e6054348541ba58e136aa03c51526354ff612c853926654fbe5d88e67183d322e6458cf9199616ec65553e78cf60aac37c5021a04205629f0c3eb055a0b82037c06f00720994131857127314f7e29c96531f0a15c488b503faf164f8c3c3903ea7af024ca2153d38b2a4502013c52101f6009c90853cf83da0f5cb4a53cdaa8233c29e1c6190c2e311a89ed13d0f29496e3b3925aa76b0f9c1ee52ab9ebe194c7ae50e5a556439259ec5cb0b922cf2129c25301054ec61b68f54a75f01ac02897e8a753463455c93a7844e08a459753a580aa11fa9d1c5690b654e7e5d385bf17414e4e54d87af152d4836293920ca723415476e82bb20c14dce0f88424a50b042c0db9284a6e3) (ReplayFast.packedGroup 6 0x52343db8c2692d31ed479746d7829220740308f2f077644bc1f7913912d227943ac833b0ebe3c1436b8f3f13ca1d6489183bb225e118c3da8c228daf052440e806108923cbc1dd912f07de44e44b489e50eb2448c110833b0ebe3c143da8b37135219d4ba98039180a47fc7998c0d14ae151c04d8a0f0d8a1b5cbe38c249e7f1d9c01c91b127e53cce1f78149077644e43079133039e074c9c78e5e9e5f0eec89789e50eb2448ca3a4f238f5a308233ad0a52ee2116c33a4f058672279276dc46f0c1a424a355c671041a1a3a2c0c6ab0b013a96028808294071eb4a9746ab8d621cd231aca030c691086355842094ff29fc0db81b51e0929fe00881b31d49297e53f8a790c3e2a3236bcc270dae3012355cf65037206cc740458194be098435581030656020c0288580962f104c212458187e2160458b4eb182d2060258bd8bd03011ace2ff86070ae51aae52f825f0b021aac3598b17191a3ac258bca5f162e16041c881809d833b3c0dc8fce9d6301449d780cd01052c5e2c0842894bf1ac4bc586ab0df128c651896192842315c3738b16946328c463197c3164528c6a0f94210db22b7a354c09b0021160635586b10df20e3e1da978a86b7197ca59425396ba1eb45af415782ae3dc498c847a82af4c6423e401380d6014c106982b0026020c12980cd01a603549ea81570d560d6c21a96551252128a1adc787019a014c0358191071e0cd41ad92d51ef50ee695b97ee82af014c009820d24a6094c0ab97bf01850e3e346970c82af004c029820d04a644dc0ab43198b0204ac77f415780d6014c106982b0026094c04180cd01a64f5418c86a924a6090c0c88eb10f0e055c967837d071610a20abcec100d6014c106982b0026094c04180cd01a64f5418c86a9048606443c3838f047a0adc1dc83671da6118401c93af2ce6490c08f81571d2628c453086e30e2a297a760c053041a004c929823d285e01ac029820d3056004c1298083019a034c9ea83190d52090c0c88eb10f0e0e3c11e82b707720d9c769817b06fa4e743b092cf023e490c749871502ae3b0451d86e7152d3b0637286e11479055e7af8fd91dbe055c79c4eb188c659c21dcc01300a6020c18c80d327aa1aa410682530f0e0334c15806b1db608f41218191071e1efc1dc83970bde59cc1be83412dbe1e6c0c09815281630da753c7ad188d0ee60358053041a60ac00982530106033406993d50f0e0c6435480d51db606441c787bf048608f40688ea7234e1d849d790c303020ee47604ea786fa0cf4b2a83410f360604b6f8ea71d6230da1c7c38f02d217bcc604edb8f0e03340358335076217bc49487610f363b6a18cc20d00a6004c129808301a64f54066806b06313c0640889f29db7430c760cc37017f580432f406f8bda14dcb3e401380de05ec10680131eed009e3278026802701bc0298ec1247605ec83b805300de08340098191026e05ec05f806b1db63b8677087af143f3e7c50f4ee19f3e28aa76dc039092a1362760c013143132261f583dc8f7f1e242da93170ebe24a2037c20d00de1efa5c0d245197d01be009820d00de0eec0c84a4b95d2320436c8c7881431484282854f23aa02824b5c7ad162524a6ad096e4861b1ebc682406f80260834029806b032201bc19a826301b20c34ad684952cb524861868262912b48a42c547bfad0a495ca0197568e1b06c4a26415b812a056c7bd46af8f5a1ecc6414675a1864e322f7c761072f15c41cb4533924615aca5143978ade00e21c3c0452509064602982430cd65e320adc4432d8101be50c819080270834009806f24ae44dcb2994030e761b049f1973080df01ac029820d00de004c49f838708ba59544d3815b072e14c67b18180872f0ed403743938b7e172457d438780d6014c26b8013127e01bc18c86a90f0e60ac106923b04865c341fa835707624d9218cc787041a442435a923b048619d41fa8f7a80df01bc8a99155041a014c12183bb085101be26b820d00d6098c1868013127e1a2c23389a700de1ad2051cccd0f5a332a037c15b01020834029806f026e04d411e893b014501be03796e282b7004c49f820d00a601ac7b7817502f2056c8a98428860b197c9b586428323083491d824307ea0d7a0add70d02c2269a05fc79b226e495a051d78b22a651c2037c06f0146478c1dd8180814701bc009893f00a601ac051982b041a5c340c0868b1702269c1c3811f0ec1028e8a9915507e2109a037c013127e135c106805300d605e40ad401389ae0834029806b0146004c0378f5d02f202fc7d7809102b7045c4d3923b04860fd489c835f04c6495c18695ac817f014c7eb8f6f2116076c79b982b041a06cc05f8edd011e056c3ff881103f203e483082d70195056e0d9810b03b606440c990550bae4f8cbc58673072d02fe0d9810b01da01148b491fd256101be0518053041a056c186943d2e1a056c186943d041a594c35486950d5e0c641c984ad09ae028c00983050a46014cc15806b08ba119c29880931702269cb1f806f017e63047708f591e9a3cfcc5c80fd11121f542998e7d05a65b82299c045036e4eaa298c20d02b6594c34a8319072612b426b80a300260c1429185310122023c2998ee11eb23d347a58f3f1cfa62e407e8045057606dc9c188888a670c34bcc943c8a6311740ad830d287a0834b2986a90632))) (q (ReplayFast.packedGroup 6 0x41bc8e651a5881618726fec41104c237f4214505588b647526fec78706020c0c6fe4f998f664792799c62d1c213bfe12f96d099e705840c14c4d8826039a2bec55b02563bfc2be4c0789365f5255dc3f5066a5c2c1d8891506b92ace1f597128ad715ac8d24919875a2aea3d5d12f230d1de6948886718ce2f3c6269529180a319c62c932914c20ccc2008c3d180e312c7cc8b8f15661eac799835110a221948e2927903120a74b468e0f1ed61de23d5c7ab11270e9483b47ab980e312c2ff83f10f4a1d3c3a687511f322e3c19984010eee5df4428885b123221744328373238a09240c4968d0bee311430a855b19e61eac62f870111253e666038c4b0bfe4d52603c3330eee06342ae91c510d221b446388cd0cca301c9924c4d90ce319c8949528980f415462f4a638aba573c8e64867a5c21eb4942929114924b3c603886726524772433d1dd187e298c62d88670b7e311c7f08477186a114462683fb0dae2f145c88b4302561e3c9b14c4d989a5e7443488552efa2e441f786d7077626d488b81ed1f31219e5318c3f0ee2219c1fd930322765df436b8b9090cf30fc531877110ce4c0e48587950dba2b82433d13b10ce22bcbbe979d172231343b483ef188e532c8648c34989b06240c6968d18994b863d68bd107562b82967d12925671eb48ee4c439882186430f8c42a55b5e2cb5252ab8c120e52948d3b32c194a163d68bd0a49f1eb462d52498e3e1c840734f978e3e3e5c29a93069127224c983524580b2090a914d52d15b1429e19789a4a0fb1d9cb8e4ff39fe63152838c7670c1e429a837c18d2b3906de0db88fe9d9b065c8c24ecb844a089c5c64ec99d9a3b2c28285031d913b2e83785091d953b36766907d0a0e41c2799d229171d0d561aa8f32a45308ac5a0522783da073a902c1a9127a213c1355201820202e2035c06b27ad1efe03587be8bdf01ac2f7439780d60e5a494c06b1251056e035815a912b01ac44a453380d614ca8fec06b2609478e0359302a26b01ac89a51d580d648a28aec06b22b92e160358b84a2c301ac8b051bb80d64a423f0c06b0fc13dee0358f7a913301ac44c495380d6254a1b7c06b06dd33fe0358cfe8ff701ac3fd471180d61c42412c06b104923ee03588fa8fbb01ac3ee4c3180d630c28dbc06b281d469603595f2888301ac220519d80d65de247bc06b11ed32ce0358cb292af01ac4ab4d2580d63492419c06b106501b6035806ca32f01acba94d6b80d635aa4ddc06b1375465603596729ab701ac6ad496d80d625b28c9c06b2ee9461e0359578a30b01acb7f517780d65dc28b6c06b234945a60359696a27301acb534e5d80d63972897c06b256544ae035965a93b701ac4ed511f80d6595288bc06b2bed43b6035956aa1ab01acab750d380d64d0a4d3c06b134d430e0359226a17701ac9d0431f80d60c7a85bc06b255942d6035911e922b01ac48a50af80d6434a856c06b21a9039e03580e6807301ac01c50ab80d6430a5f4c76917d1429e1f687a4a13b3ddc9995093916a5ff2845c0b902021ce2449d0ef0d7d1de66198c4518be29843bc8665112542263b483f70f49417e97085f8a0af5494b0a505589ca5f1a829c29d2261413633996f2a07f0384068832b23752b6e36e86c315b53fce3688ad89fab0fec1e44fd1831a026c0de4faf80d65e040d2934709f20f6444c86fb255a02949e84ed1855a54fc12c458d88ea3b442c64fad817625c402b858c9f5702ec4b880590d253e9e61e95ff18b13e4e3b08f7780d6493a559cab318793dbe30187a488bf117c73945ad87b206aa255c5ad0f0e12aa09dc06b029604ea7b2c25f2c213d3e21784529e3308dcb304f0b8c124d52756c3f3085501c603883629bbb09b468c49bf8666092c1fe83728407026c75641fd9e3237741388f0a817b080c05e81fc81bf026c165406b80d63d3c7b287ad01be26fa7a7c3c11e9d273e1f789ce93bf1b1c4ef4f6580d6585a7b1c5ff0cc13d762ff87a49bff18049b34dcd9bfe06e46e64f598a4612227aac5d709fd01c63af858c80d701c403584e09e9707740fd4e0384ea380a790c4511e413cfe1b583691e913cbe9d890409e0b16fc8884cd5850638725f4c3e921912a2615983e293cb1d841ed93d892eb113404d8547141d25a631e86f88d8b1b144b48d010dbe317a4b4c6d30d8e3162362cadf16321b1458f46d787de25d233ad25302f912ee3ae87590ebe1aecad595ac81bb27943ae87590ebe0fbc0a483bb2272207489787670b16037425d80cd01b205dc7c0895503061aec26b91908977052440e89e50ebe162c03085890c1a0eec897933d06764db40d694250dae1d6489183ef22723c1433a803908c612ec4b487b51e663cbc3d98cd515122c3c5f4818d07563e8a799c06125cd26a637b86fd06124f624b4c06120ee090225dc81d06765d4c0308ae7035a08843ae832d077625a40308221048212ec6378ae91866299463c818d0dbe41dc640854d1f5d12ee22484bb18b229846258f2f135112ee2a38f33151e33740c68fad1f4e12ec7d74f3388923cbc79989a90f6e52346724f33a91a1edc54b4f2fa91a28c24d4c18d0d12237c43283cd053a1bf24b4c44907de44e45458c5117d633bc66b818d16221b7c34488df10ca471467e46d7a65227943af81490b163cbc1dd912f13ca1d6489186d712d2) (q (ReplayFast.packedGroup 6 0x3ee61758fb891df23bc37c47fb8f0a1fea3eec7dd048546f62909818923b0eb448e5187861e46f2871c0652d2535ae177920c9a93023c6b548d387f635220f1c1e311a542a617f90e286df024c1b74c31804630c2778c0f92b6d033e0ee80ce8433077410c4d5bad9e60f251ac4d114692d267788d5a967b148c9524b3b866a5d422e6c5cd2cb129aeab691868b9b2cec59e85cd169129a653585c90b8629a284dd09b215212cc72a556f80be11faab5c78d0f5a52dc647c5bf1999311e6478c470b7e30fa647c5c50b96323aaacc1430c1e200aaa6c7131242565a25dc1410ed20eec4f7881d0976543424d805300b25b72aa4c1f526814e1e16b9386a89f513c6fb5541830a4094b66550d8ed224fc25d8495225553de42d952ca92315a4315950c95572abc2e48aaa974717242df8ba2a04b061c0878184978f0cbc5e34cd188d21a4a2c4c589204a4752658ccb119a12fbe3b8876d17dd327664e85c92bd93d9e0d18f670bf21d7cb544f67834617ea78cc3f51e313a763a984ba9d330ca4c504e839d3a3a0c74c8f66a88308cca204c95a9ee325231dc63b0c3252429d0c75d06720cec4d3868c99d732a42e48cf695e72bcc3c693a119d554fe9e781ed077e0d7a675d5d319d554e60b389228b734dcc21281f50b714b4e5f685c917b9052e1fb92d306ca052c895553787ee04ec895835eaa6707d40f885b0aa5f034c06880d508323492a94c145225554963a286868f570f9c3d555218f5a2dfaa8ec7ad14a51c4e3c28712aa37026c757551382c60e2a9efd3df05b953fe8978426a7074e0c9b650758f5a2fea7e1cfc3185138d6b328e35097e41d222fc5610c1a117c8ea9356a9b353649d954fb8312025cbd954df88962f9aa6cc6e71bed532e04d812b0021531eb3b8ae0a98b1e34a2e54c1866215f2a51c7ad293b1ed45f6431986620c62a49c7ad29131ed458954718f5a2b1a849d6fb0256424c42c546d87de0eec2079116a8af118434654518156146a9f9d31f229a08f42b990f0a50b046c1ce506b80b201740e94f7d8cd641ac21a955499e715b49f94c6588de1a32368c78d296d14c6305911887630e5c2fa4315866a0524b5e40cb81960c54a2b86e30da24a1218ac531062a19ac347823b04660ec43c3868d18ca5104a07813719e514c606594570dc61b449428315263214c4632d4570dc6032c3738c648a630ed4a28893f062a286422e8061223e19ac7be84810a6246ea7bec93f14321174030911f293e19ac3c38765047a1aac7b28f7d20d6597496d84ff0bda197aa2bc0cb1bef1ecc6fb545181963752a27c6d11a192bb601b8aeca76303848f5c0d106552bb601a802528810e4e1c98aec9efb19ac3c386ab1eca14f483540cba91a032a48bc3f71ef9032e48b8315019620140619755046604dca204917862a245c06590db262247ac07193b0a3d747ac49f80e7266259748a684ff0c5f17fc3175425a1564754a12462f8c5e1972a10d7c90c0250842d954478eca19b4b1f5443a7c6594c37c5441927e50c64d3942f92da1a324a4c7171f09245e4a4891698e71b4463949178f5a1ed448b8cf6a7b311a49ec542183ea56ba4abc2652ca627aa0b2c3b5082605941cc4949862a032c50c845d263224fc4ab80cb12920c5238ec7870e3a098435b540f89ae004c8354c9d993a170c647453182c214c20c1d63d030529aea638a6a929328642368e3d263224fc67f90db291a252411e841302ca1aacbf953f38f125bb29efd4df05c14f66b6f893f0d1a1d6c338889492371d7448d519d8eba467248dc75512354676ad4868e9b1704dc857495787de08cc7bd491b873e0e7435596848d6b24fcb6f846f1db61a34296c67123a90e2e33790e486fb1aac89f40cb81961eb4b1b966e81970c5450c931900c219ac3c3893f01960df4b6f955504be4d7a1bec6b514324c6403087870eca24fc23c9359221e10d4835939912ae0e2c1be852d2b511ad650c931900c219ac3c38765127e1184aaa825f007258f4061948d0479032e00e86b514324c640308787127e0ed48ce825f0026032cb6f8d8b0071032e98c83b50f0e24fc50c8061233a1d9423c873d291a246c06546b58f0e19ac35a8a1926320184230893f223e0ed49a6841327214f5e4b896e109c541569b6905526fd4e862e493a12f112bce36186dd2ba6172457953cd806e009412053b1a722197c29f8734a7431b445784ff39fe64e8218ac31522d533ae6758b0aa2d745ac3d693a0a7570fccaac46cf8d9e340a668d3cd19a14e8658d86d11a0545ae3d68ff38d861b745904ceb8da233aa56dd16b15b645ac7f951e5843a1bea18ad1e5062a104c9c8871b8e361cd218ac3b5062a4e768908424a72324fc85a873c87370cd41d797552f0a0e6a9c1c5630c022b8c08885fa8d6b1c6c25086b4929324fc85a894901cd4d862b4863726c14dae5488b65013631ea7f7c3f31fdd4d9e06895a694870fc452143158f5a0c529b2c7670ac61d8218ac7b506294d7e3b390ab23294d0e2fa879f0ec13256afc8c9495db2bb42e18aee882b0e6c1cf841525854cf6af08b64a62f10d4aa953078c8207bc2fd530585ba49141705303ad5e1622970d1b508f649c224cc71b09321ae2967c71b25854a163d68d0ca3cb3e6436e86d51bed477608881aca39b0cf4205949d29c5053e1d7814ea0df) (ReplayFast.packedGroup 6 0x19d600f80311b4224944cf847d12d10ee61dc89fe8a835cbc4de435d877a1e5c1ae43b99b8a09ec741435d86ba52ca1b8c99510f20ce48e9435d877a1e5c1dd83bd2ef60eec1f7842506ba0dc429e873486e30eec8668325211a0d740719341282e0c8472c805d077204dc2a08f7706e115068668329064a42341ae80e3077220cc2a043b9877643341ae80e32682505c1908e5900ba0cdc06e813718860ee497884fb12790d768668325211a0ca419083bb07de039c9b9835d0cea0d921aec3bb07de10941ae90cd06420ca4192908d01ce03741de83ef0ed244bc0fa81ed122a366c309955f0ef2314e23b84ca922b40ac21e95f721f65ea21aed0cd06420ca4192908d01ce03741dd83bd07de109489781f503da0d746cd86132abe24543bc435d87de0eec1de83250642423419480e7205616e43ac835d00ba1da4897813718861e942778c5295cf378c57355f79ed64de2afad0fd229157ce21a922d094a57be39a9564ab5f198432f86332f9d49be31986312169390ead78dc49c7f1af493784cb9c86132c26984c7099a38fa32cc5a10cb157b6339856a9b9b37346f253ffa16e1ce22b5c8f50ad600e296ad3791f624d226edcf851ced37666ec826d1bb5390e2658e43099213047274e439c86133c84b4441806a11f2038c44100e10ef61de83bb25aa0fbc9ff8364877b05041de4e59aeaa43d420c4e4b97fa1ec45f54e4187763962265ce410996130c2628e528997392c26590b2abd7318c619854b18a14b5696a83bcabd3183c3088476abcf493c62c52d582824b521dec0dd07794ab638a97c7255a3daaaf2c715209957863d68b1aab5f10841388e82ab5b43bc9e09348a12b5d7c27f508d9b42249283dd15127ba108a72ad1ad085538363d88ae08d37181c87f46998d321a6c34e907a8d3340c434c903c997b420483985091d9d0ef6ad783bc98a71de495b96ad0a1e59ea1dec3ef07760ef4baa8c5293232b4c4c843bd877a4b5409b814507760fbc83b842b084a0ca465e8e0d0e2e1c54254908d1caa0254621883328da4adc27784130ef14236049946d277d395637e92870cf60902706cffb012650547bb95772d3d37c68428e5504f6412a693d3bf0e711ab6a0a8ffa877b0ef4baa83ef07762c7440e90f5067205143569331146243348e98879211a3c2c36b84771a4e2b4ca9f8990964737dc37fcdf116451ab670683bd877a36841dd941700ba04dc7bb90950d5a4adc21a90ae8d5b43bc19b87691a2a1bfc35693c0a12b425435e9290a12b0eec3ce4c5d80321be248ac47709dd0c2618482b4877b0eec1f7842b204a0ef49df89151aae19b4abb9094922b4efc0c3805d204a0fbc48a8c532476090401b867b18ba5a8c00c8ffa922b4efc02e822f063a2454abfcffb0c7a006433c90f2922b01747fd83570ed2259c48a92db2afe1af43bc509594024a1a7fdc6f90df602547bb4c5d8f0e55524b4c4ef0ef10ef61de87990f3644dc3aa8c5d1ff646cc9df89689ff70fbc1de842a922b19cc4b3891508861bf2720d099212a13447204e0d877a1e643ac899499ab474c783842693bb33544ee8e0d04ee3fea66ad02719aa3f9a7e9c05f08f93e9635893c09daf5f3c33049919fa63e9476b89911c854b561dd83ef2b5a1092356d5530d5a4b52adfd2b32a5556ee02e90f10ec244d43378240ab6f2b843d68ade9d3f5b3474f517581da45d215ecfdf1d7a0af480f55af87763f761f78fdca78720fc06f5155abca11f28a7d15322aa108a87ec7b30f5a2db27eecfdd0776453a866c3bb2b55423661b90831ca63f6480d90492a82433484687c7230243f2412c3bb07de0d940a28995067243d49658824a29f0fbc9ff4fdd86ca01448a78082904b1a4c4128461124a45da629c18526e650aa621d197086e08cc23e428d851a0a1c13d8fdc9883310c62093c318a556b61af920d02f956ae1f7842aab5303cc1004de380be01841b249f99bc627e2ad3c7af190956766618cdd0c3e342271acccb19ca187c68846f59c6a38dc84084b920f1189e37a86269cc31ebc5fe4cbd87de0eec21591371cc2494cace4cb58a8e3202313ccbd19f6187c31346f5996a1bd431351b381ca46caad2c08f012a1462ad0d07b207a1a74843559d8776550436b51eb885610949a0830123d5566e4b6911f1cf555fe9cd91b7232955e611082c8904b0fd4412899f046e29041ae81452af11a0647088af0d02545e3a2857e85c7024c04782e2904b08dc1b188250eba55fa412c237133e0d8c412875d2909442e2b08e729c9b024cc074c118aba545a5ffcb4f0b7e2d525d1cca50b7e33124edc7a31c9901c6b58807108ea276a5cdcbff0b8a30425ccd49f08ce442c8709787103e136a2e1cba31732170c5cd5597846e267c1fa8a4106ba1174236912aab23197c7b19600aaf75e1c26d557988c244aaabbd247215e434aab8c2292a291d0e1a587430f2955b6895835caac319ac4b9545781f6558248bc769122d0e2e335838a90cf1e344334adb87e258e2362cadb0d8905ae07e816aa46b1dbc91a4c31805e30c210cc525043128d62568a34967b03ec59e4dc381e6370a869d24721a54a9650194e4a0ab218482a4f658cee3d922d6c1ed0b593b461f58ed0a1d318cc32f4439887243a2866c0412199491e3379456a41b0e3492351ff8aca47fa862c3d92189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a412656dda9360e62b6cc7b328f252dc7118a98adaf2e841d68af8a13f0cfc84f56cfa65252ca48dc91b0d1d5a1eb6596870eba1a3ab64c3f322fd5b1e3da92b30b8a33026adcd5b18855b161da977aa3a30fcc8e856c188da11748b656bda91a52cab5ac7ad306952f63d98cad0b7e52f2b59cdd52d631d9429856af8b925a92711c12b1c45525e22486929c47388ca4b8794ad5b172c5d6562b8f5a2d7c63b8b130136089475c54bd8bfe4dbc6664b7b8aba573a55ac7b3156a52f41d58b7aab9f04acae7977caaeb1eb4b154aaf8f6a23b64769575155d5a9e04d90d9a1b2215ab52c7712d6654b2b4fd3291ba951c6a38952187560eb4a905471ad2e0ea4a384ab5a97a2ad2b4bc7ad15715a4e0958a52ab0f561ca7a505f89f24b4430182591cee14fc071905e91df0fac15688eeac6f354c02d884aa12b13e4968988512012096b1b83712eaa20920d6c1ad035600cc07082b521292096412833716392096846878d104a546e3d6951b2d2e0eacb4f551bad261eb43da951b2d2231daa8dc7ad2d4a5a9c3da881d07765a44bf394d516be089ca8d56a7ad224a92b52c7ad2d2d5a7eb48949cad2f5a44a444c6998d2026c5a65693963a4e841ae569187760fbcb46c42b1e431b5caa4865e96432c8457c8aeb1e422c0a82bc7b3195a415c357567399523294b398af8acff1ecc614567d8e2a3dacbe3978b0b6e1ae2b3cc6dd0daa2c92b3bd73126920ad40728f84ace74c545a7502784fe409a740c18d1d0159c636c8a96acdf0164059566da6f23ec437d4e2b9c561b34640809b16d538ae63e809b16cd2a9651e8ae901362a9270ccf5b1c3209b471555f9abf209aab34c137028a00e2b33d7872dfa1beaa0dd41b0cbd481619b83e907c654d490249ef8b6e13bc26e93b287ef2bdc65186d919550cee1fb89ef02820eec40e833b085610949b8938780b24e1ab32c77b049e1b1cb8a9314acc7285c98a565faade60741b1565b879a4c94b2cc29d2cab13949435651959e309c36c8c22ac73099c92b97e4ac2b58545ed54cda99a328ab0ad61517bd58de1ae83bb2b2d58a697b8f8cac3704dcb0cc2332861585e35582669fef05ecb634fe39fee3f8c13b8e08ac2b16ec5f555d387262c4458085bb15ed2bbe3da8b0b15ca2bbcae99056ac232a2c53985bb14f51ab642786acac1b326c2288c74aa635ad4633522baa6215fa7d3d22b1f4d425684a90ac941f026c50749f793ee3202affc33704d657fcafc4eef969a31a404d8a729d1b3a347778010ac0b0aac6a656038aba5182affd34b0382212aafccd5300ae212a202c04108093a568d38e94abef20cc37c48779eee21dc01c55d7abae49d2af9c03909fa2262ad2c8612b491a8e33286a2abd714fc73b55d78eb65bbaabdd57b0a2d56ee38a86732b1956967bb9364a9530f8ca9a893ca9331194bb3546188a252a4411488f911e039aa16d379245a1bda8aac5bd14e531869bc9155006e3182a15d657285515be0cf86050ade13f42fd46a18cca1a8450b8682a52b19e443bc8771bc5318633c90ac9323318463386c318b518ee31d89909a9b353416e522ba4564a5465152f98dfa0c2437b52958896113c63c522b889a113c63450bda17a57aa8ecd27510663fea8aac4a51f624de407291e4a15b597c37b4ae3806a180427e8ae293af275c2df89e0a0c3476466f4f439e863da27eec2b518b939063c5963c9c7f33a46428d0927f632ba6f1c4f70df9137e24984de9b37539c664c7ad121132de3d88cf4988751842fb4ae78b6e1362520c4fb25f127de2288caa937b103ca16463b8c76338c30b8cc8932318ec67b489b996e226c9158617199d189e3988626928733e43d88d1086bb0eec1ae4711a0c2411413a90808b73014486f435d9fba39041ae414b829608bc11a9536877b48b435e4371877659121aec35d07765dec1de435d87760fbc2158371064a4234194832106ba0eec1de83ef084a06144da92c286e30eec1f7842b07760ef41ae93e506e216e411b823525561da4166831d26aa1a6c2ff8711282e38fc3bc471186ae0fbc1dd8425077a06140b3949b25e116e61dd83ef08560eec0c38371211a0d741dd83bd07de1da41ab805d0dae0c0419580d10b7242b409b81850cbe16acadd45b9a82a213cad792f086e30eec1f7842b06ba16e495583bb132a0fbc1b290f5077a4f9418e832312761b5ca9f932906e229044cf8ae72a6639621b8c3bb146211dc1b889908b730eec1f790f523d50d761de879706b9150627b928686bb16e4baa8541046e08bc1ae83bd0f120cd4402876901ba4a54ad296c3066a1da4aeb87dc8a830ef42dc97552d8616e41de88052eaa0d74a599499131e104c4b4871101b624fc2a087350c7e1f0435889431e8627a4515861913ed25a691d87c08b7316e48664915877610aa33ad493249916e6a5985b906ba0eec1f78325211a19d49bc896906ca0d7c8d6891492d319d4a59832506ba16e4aa393792be6146248acae70a3119d6a5983bb07de0c9484685b9077a128485a9373030916e61dd83ef0856037433a94b307760ef41f78915282e0d7c3af87590b7246cc21245b98b7242d248ac0dd29660d7433a81370776263c1928329122a01748d69577279a50548aa873509de14643bc85390f5524561de83ef21ea26543af87590b5e10942dc91b30c7d) (q (ReplayFast.packedGroup 6 0x2a543d693290637032c18d918d0a162a843578b4711d2216c8e49585181d2d1e993881b18fd2a86285831b231a032c55094c50f6a1144669958518412a86894850b8636032c2858c6b14ce388c2e585bf186a4af4636450b819646342858b3510ae23943448aa108a22be259ad1c906a62964594c3b523492a864c68451171259ca285cb4f148e114409592928637032c55c8ba1165e2e5c9d384510f6a26345d988e7113e22d418d8ba72252032c5d08b970f6a2ecc2288b2f15de142c27292eb17564fec95e96ac952b1eb499881c92eaa2d945dc8b1b044a032c1da900690cf0ed475741c9a66207244338a9515412a8e68386e316352a863d68aa10daa1b7440d8b2495434cf45dc8b1b17e60894371952d1a0e215c38a8f6b107e1cde14e95dd0e6d28b651686d5154528b655086e316c1219e54a886729264cc40e48867145a280c3d698310f6a1e345d98c7717da54b4a598857107e3dac14e907d287e026c5464af3afa259f2516ca9510ce524c43393310f5a280cc1894c5145a31dc5ea96af172d28b622887b5131a2ecc5f694f711d1219e54a886726624ca43d68af9154e2c6c5758ac715721144516891d92f24aa2433d32922522a543d6933103922ca49d3891d170e2bcc5b68b3512162d1c1f3868910ce239c47488b510b659242e5964f0f292e1e9988b29170e2e24228881b0d5d2e263c6881b296d2e1e9988b29123a4e9c34488e910b62dec5ea952d172d2dee330865f0bfe4f5c80690172f5a3ae42829010966b1eb49988b29123a2db45a38b3496db2f545cb8c6b186a172cb524b4788a2113461f4b35a66211dc48e93a720163ef496f8b351d662bbc0dc9362966b480497d80bb1fc6008c66a4af391c232645798688923b291c59a8b47165e2d3c0958451123a2d2e3a295ce96532ee45f98b6526d60894a968857107e1ecc1658d0716430c4439e4af395e62e1c5c94af3abfa2e2253ac4510d11072653a81c9266203743d68a030f1a1ed4a51952719ee46348534aef949e026c5cb4aab9e1a5f9c7574a75a652072654a81c893f31ecc683493785de588a0e4d33122d60724998893703922fdc99889f915dd28b65538b1b2b722ae24fcc1c90f5a1e343da94a32a4e5a945af49c1abc6243249bd2d3140624dc55587ad19d6463499349378f5a33ac9d39326905718dc2d845c98cc2197c3d181f508490a6e2e594b6839344a40e442999aee361c1388d2283934cc40e487b320ea1eb45b68bc1164a341c6868bb5214d07269988f630b9207243c782990cbe24dc3d68ba317fe4e7c5908227193220ac4e086430a7e14ec39c829b09b5270633087a30cbe07cc0fa8b4b084e0a6e0398311053524de32f86310c66270490090b50122007c01689251dd2054c20f87ad13fe24da4e0c65f0c6619843d18739084e0c3c20c8af3012227e214cc78d0d8a1eb4623865f0c6218cc4e041c99ec6172499881c914ea45ac05f80b90cbe2fdc3ca890f105a2ca4516853f0a761ce426d831100e60a62516c6610f46197c32181ef03e607d42128427062228b45a5d2f3283528b6039817b05363a4c5164b298f5a2c8458d429997ee1e54487882d05362ca414c87ad274e340a53ac78d2662172453a49f9a30e49d24e0c73d0f5a0ca485a802f003e00b401889c11f6e020c4fc41c98b924cc43c68a750cc2197c3d186310c662d2c85a8af3084e072439c4b4b8122007c016808f02a61eb4749893695e7197c3198631216a2d2c39c8081020a136cbf38493279605fa53ac6c514ea42645798ad28bf3024404a85f896970f9c85a94fe95e7420c7ec901b1dbe28b40dc81b51e723ecca318ff70046099a53ad2010e79172654a8a75266211245fb85c922d61e343ca890b173a4a9253aca7526623d8c224912922d62bcc5bd87ad16422ffc9cf898d11ce23a445a885b2a5a2f747828be095e72fdc3ca890b173a2dea53aca95266229d43c694b3089239bc894878d0d822dec9db878d214223a43d990fd28f237dc42d952d20e929d653a8a95a11a1e3440e8b1d02820cdca8d4a7588924cc45a585c915e64cc44cc844922521984874981512e25f3c32f863127224cc45bd87ad17b246342108689152a29d45418a5311be19946084bd9949e2cbc55c822708412e7647090a10d121eb48c68bbc96f71eb45f98cdf152232945bd8bb896972bcc2249331180245ac5fb87951216238489d8a0321424da45ec8b9d2b722d2a600c9990c8a44a433090e9302a25c4be7865f1d265eb45168eb720263c5c7df900f0a0a4a5a579d3311cde11242e48e6f17ee45ac2248795121623843da8c008b932bcc2e492d38f1a23a442d87ad25a660d4a9395b92549172660085c90f5a59ca600c6350d1257ea5cdcb9b0b7e30021d8d16907615bd60b78378aafb1e34abe40a181e202827adc7652dde05a423492610d2138666ab8693288e566a44ac5611129252633686fd12925cc2705cf5b1c32382a930c75b24c15b7674d94e327c65b72b79c7ad193955ae3d9956aab23564419552bd876a4af2acdc47508c6566ab77d7cd2faa05a4b40838b08c61a426adc5630c02356ab76d12122fd0536307814d03a54eae30793aa9cbf183c1f983b50286073c0e981af1cbd37e630583f31bf15b663d6878d2db15b963c69479075a37da2dcc1691d6216e40c2424d8d1e) (ReplayFast.packedGroup 6 0x4f9c15580a70e32226444784fe970f19f45bdc23f0335209e3d6882705323f845bd83ab29112dee14c8fe129452be61f48af896970fc45a54a6b856629aa5a3cfe12965209e5a3882712a71b5433e87ad12a61ed467d4827904e1e345a396bc96f32c74a94881c904f2d1c3d6878d0f6a52cca51881b16be2c4c67b82270cca4c54127882711be0a5447583112a122d824e3c609138e43fc3a9874f14ed2d2e30184f91ede1d443a785f5263a4b440f7945110652d1e7f08298961f21ec9084aef89f20964768875b1f5d29de156932f27fa4e5c89745c989f24b5a14cc67d053217246644a538f622c3a14cc2990b921eb4a4483ab2939241640681bc853317243c6829929651dc630d8a768533523414c87ad01ba0a6418c93cd2a0e1724c18981d0f1a53545a5945c8b93172457786ae8b93172436e8df70f5a254a2e4c29907de2d1c3b883a5075637dc36b89150cc2268c2e493410bfe24123b8c77101ba0a623b8c7ad0f662d1c3b8829906ba0fbc3c683190442294c117823513463e7c54c94b720ae0eec36b891508a216fca5e9177235a1a246668ce7006a124c473855d2a6622d456381a90d912d2e04d83bb1bd1294e14c83ef0ed23d7452949ef866e0ab49a589ef1d7600d40d44b4795de55d257cd4171a2a0cdca544aef85320fbc3b48f5d1346294e1dd9691120b3454902429985320c643578861a91a08fa14cc2990632212e482823e85331eb44c887ad14a60c643c68af9053252cc11f82210f6a528c425832f12822694b3e8cf690971e34a51945d08a22d2c430429986322bbc14c454586622f1a14cc31904421e3411f884b05322f7419789a5195221142a24af9863208fc538c78d14df5234a3c4a538f5a294c36e8a3e94a754f43d68a5315f253aa529ca6f0752294a537c3190442294c19789a52a2a1ecc42b88e50d121144537881b14e12be618c8aef8d3608fa568c343168d2b1e228857e956b1d9c2b1916f20a92abe3399194952b175c2db4987af165fc24a9c81b1fe52186bbe897910450c660cd8953075a0c64430975529e5254e18c949290c3066c18c8987155e268c3c683192965125e0b487892f9a5f542b08493092e42945c28ab5152a3dd44308952956b591c8a18264930f066c18c89872eaa224ea7983ad2925038607083072bed211e3da8bb28633066c44997552dca066c9989329108e0eb4af093311126066c1d29329108e0eb483b97550b722ca406583190f5a2bac8c68af908a22dea18ccad30f5a28fc568918d188e0c6457c484791265d5499894f111265d540cd83a50b7241dc330865f0bfe58043d6969701722cbc9cf93a715de3ada2dcd2bd0b72211a449c19b074a224c55a83ef21ea2b06790891495632b045584ab98456026c75c4ab195620eac5bc4893930e224c0cd498783360e944c394709323548455c83a9158d261e3c6908d21ea546a4b2c965075a261a367c78d13221b6c367435586aa08fa415c16710550ceead9833a96db1994b324b618d8e3f925a3c67b1cd12b8e2b18ae2966b0e9cab84b09866a5432559c03519e52aa633b909e9547164491a4aa18cf2378a54ac5612841254e4a997d487a70f4c86244bb9c0e12ea1aac35706a920a607d882894cf10c48de49f99b4251b2484c66b2a25091e64382468393172c711419ba66207240cd89058f5a2a8a425d4b705330d24228868911d2216ca8a8b352d260d4a0cdc7ad154207244258299120a066c96c831b9212522418d89f8920b0a643c694b305321eb44258aa103920c940e69405053a24144a089f929121e3411491310f6a53ac0c695b093f31ed4610490592122414a44831b8f1a08a4669845128b90a6642587ad1542072434d829913f20c6cb3f8a670d5d27e614c81c90d36212c3d68aa113f21abc4828a679bee1e341148cd308a252da4fccaa10f5a0a640e4869b10964cc42a28aeb14ce303c63582292df625e45a34545920a27e4114854515f21144095909314c62c0c7378b0893f30cc466989a508a2206c654490586922b4452c8c190452114494942998f660724a02832515521eb414c8b2490974cc43c692a50f5a4cc44fc81c907e20c940e6917b280a0a9c482917f178a4bec5b0841903e205fa0cdd4051096484c04780ad152a44bc9fe875d1eee066c9a5488f928a3ccc4474aa9928a502c3a9874f155127be12c93fd09fd0a6659494051aa658dc425831d0046013c131940507e20a6443c8f5d083e27bc7684aa195661e3455094b296c324ec92c8bc4954307244d18aa095672a840e483f115652a8ea46967915452ace1dd86d7122a0c0472c81f50cbd2a863c69527154207243c6831b28f124161f8917f12092aa6909940510964ff46a48a9495432a840e4469b8ece1a6a550c78d28f20fc419281cd22f62f14a02917f054e4bec20c80d103e224ec0bf4a95855a3b446d28ab30a723b32546c2ad26663aec9248c5c920b502c1f8818f280a0b741838aa90831142e1ae881d163a0514a86431b8c1625145e2865d242642dc99641c9a6620724baa8a950f5a0c6c28587b5265231da285c7ad152a4cc40e4975506361d9cb8e8aa1152a072406587ad231a142cc1887b5151a026c5b088e91086216ca1f91c912092d863da8a8d0f1a52cc8c6932719ee1c54845962a95430724baa878d2a4e142e99881c92eaa))) (q (ReplayFast.packedGroup 6 0x395438e8f652a223a64967479397da0e9483b813f1c0e5d5433e8805282a2fb41ae83a507de395474c8241042641ec0b295f68c5b0d7440289ad1cad04fe89b815b0cfa04fc048801f005a023c4b089832f8a08a43168945126a108499481528c5b44dc09f815b1ed1080ebf38186827f04fc1d2865d226e080ca3c43c98cc256443d1917e840704fc594913702b60e9410183f120ee4ca4215842517aa1bfca5b832307f6104c1148877079244a49c943c98256399c428886523960634316960a840704fc89b815b0cfa0e9411f961f07921e4c101865d8cbe448439e8735084a0ca485b4203a26e056c33e83a50d8228c432486ff229237f47f087bf0db20a3cac88c8127ae080a1e4cb291d5a182c964831107f60f2432e8329131b42dc39a47938f2625d699485b88f271e4c59486610cbe1e8c2ff842b084a58041908413216e039c29b91e48f27587c5948bd50dfe45249c99329296e04ac733885711ca26347f089f70f5e2e1a09fcb29027d125e38b8734827f44dc09f815b2d7a125a324d6711479125ea598bdd092e1ec458886c719e9125e59386c71a1d04fe89b952717da44dc0ad867d074a125cb648bb320ee2ca41908329216a08fc09f961f2a0251743248b1119fa20cc8f284e509f613ccaa595732c1a263446f94db224a048c2ed8eb12a89192633e87b11066479427d853709e638fc3248792827f41dc09f449797da44dc0ad83a520ee19f411f897516522a2cb0f8c1f092e51740958fdb0cca2e7224bc49716ba2ae45454b9d97ba33d255cc7672c3e303c2b186011126539c7d68ab8956b329c0958a9292eb587ca6a87b112ea535c0958b2917ba2e724bacb292a02587c33e823f12ea125ebea8bdd092e31824bac7b112ea304455a936d02462e72608c89b0c721e4c80c49758f621d9ca6a8c67181e158c449897529cd224e27c88932f025f1c3ae875525ee0de2607c89b180318e480e4bff88162fdeb6e878723992fb689b94b297c304ac57b4a45969a04ac5224bdd8f0e3dac86597628c9b1e1c326428d8ac245bc8fe4287831a3e0a140c281051a380c7004281850209bc1438e1287930fcc305947922922f54115833117ba399c09196d5039e025c0c482cb26760f225eec85710a220fc43282cb29f6472a5ecc18d17512f5661587af184d2e766158b9d1a1d2f1e1a096e89783039c419948b23c92ed633989a90b6e41325d9c3f3162d2e8631c889b217118b62ff862d0cb92e763328fda972719e48724b89976251545cf4b87990a11446574b5b8cca2d6a31dc6010c752cae85e8cf9196a318a553ccb71a1d2596306851691274d1c96882512f024d9c0f7806a8fbb54c468747939f82405231dc5631885056e33e815b0c76007c01782412eaa1eb44b2463b82b619f41d2889301865d541f78805026e4f343ee94152f0a084c3e081650c761b5c21584111ec6564405f91d88c77224c0ad867d2eaa5e143e080c301ba2a9c40294151d36381c3c980cb0f5a0884091878d0f6a56c4a59945d29d630840c6855d225a22cc45688e5224a4c9c2ee881b0c752a9e449815b0cfa5d54bc287c10186032c4c78221024603743d6878d0f6a51746608c772ffa1144ada4893954e19f40ad8893047e3f8418c4aa7a252224a535c4f323c926c655383ad165d04fe59490d7027e397a4d6c169124614cc12f8e44827f0fcc3078143039e4eacade813f23fe3b4c0be81af08160c6a326d7c721de57920adc9b1135a0e9432683f5259608bc09b805d291a1b5c2158411059a3ddcabf815b0df9284e769808300aa14724e0ced30a3926b6a4696e492a75f34bea853b1eea591c0a6c0132ef502b6056814c90ef0fc407391852ed11efe0b4892309361d44722825f0f7e01fc0c2439387260eb42e1484b8d8a1e4633992ac815f184405794868c6b57ac37b430f861e0cea20cc827014e0cec33e8827014e0c3e1f981410776591409f924325d1029e0538791014e19f4187884b03350c3e7f08953014f51c405340b1a2e61092053c0b1104e1d9c86780a6860f42ac7c9421f911e44d2058c827014e087c3c68a6b296602c430897b3064a2f148e389ac827f04fcae5421f8f1a29aca5980a7104e087c082d11b24ea0fcc183840f061e03540548329020a445c0bd9400861f103c93a912f10662caa183c61107e61e943a9818f2e420ca40cb8418843f209c0538a6b0f1a446c31a8307031e590493a952f0cfa08fc30883f30f4a1d4c0d88425083207540f781cf14260744091817b026a025c1878877043e0a74a7995c72d6918d631a8827014e446c93a952f01c20fcc30891b3258629ac3d2874d21a219f42d996f3170d18d60538827223629ac93a952f0cfa08fc30883f30f4a1c940d8841903aa2e24abe8db3095a18d46ba8d511ae227049394b898cfa2e1e11f8d5d1ae636e46d8864f0c69106688d927510662cac692430f9ae6360c6ae8d2100824e12183c1f508320c1c18786f894d73f840534a43ac0225064198734814f029c3c694b32252209a447c0372961211eb18912e863729ac8b640a7904e19f405387670c1e066c5bd9435064a250499f818f2d3a5562053c67d104e0fcc5c38e4d064a066c0c780a7111e4cb438b87ad225e0c6c423488faa5e0ab4b1840a7a86a0fcc72683250c16502c83587510e9e4c2c5219761006e) (q (ReplayFast.packedGroup 6 0x6e334801b074a14b4093865f0a6e14fc9a44127874a006c83b9137027e049a18bc46d08ba15cc4d3430da48e0c5c2404127824e135418646b594fe3dcc53f8e911de519a600d83a520ee2fb22bec7650eb619bc2be463b8c321dc22dcc2392661120624080390472434a2bec789223e5bd401c457382de0e045c282648a5b0fc4212842b08264612254c67104621a421dcc75b1aaa42aa093c1271a110e063c48bc686fb317c2de8ca6849b4a143b041618c0e509485584630b0d006e00d83a50cce006c1d281610cba44a47f083b882c309343d68160849b12a40b0824d2662006c2969129074a4ca48d289b106fa5b5c1c084e52cf50e062b983ad174e2e5c1c08a4e8ae72c0c51f838115d514b6b7281608953058409f84d487934c7c4b64381ab32112cac34161803644a400d863b074a05844ba84a9070237f41e444a9803618ec0b0866b0eca0e94994824d095214b42b987a30d2610948a6931f24a639b4359928b02f915ce330801a8a5b0e9493f9801030d12a6b76801a82c318ec00d83a502c21e2435a85b882c3006c1d2865d02c109367f0801a82c3006c1d28161049a0ee610183b92dda0cac208939c8773034cac898a0849b0e9400d863b265244dc0b0903f234a4e4c7d584a90a5a5594195921f08220e6412692f724a61bfc73683b88a5b46942b944a9874a469406a84a90ae6040c2968e6d24fe0934277893510f22b7a296c3a51f56035425491a5272614b42b9810302fa4bdc77387af0fb915ce6f9917e82c30e9400d863b265219a42be85731cda434c0b0891a8afb02cc010805921a515ce00d863b074a18242be9329173219a492386090eca147423997ff02fa05842b9896d2de24a2cbab46698c1252ac2be96008ccf44a44ba463b803608fc09f83a5226e2edc5b18b19044a44a47f091a5151e080c63c8c230136198432f85ff1f523a0466e459fab4e32022bec66d212914b66318b6b19962efc54b8d0b2902320465584870136112c008927f1da913563d681268407207c101401b97da006c60783790703436c71e9319143219ac98f871d134e039c12f816486f3436c998866d12c205944a04287ae360e04b6f852c8037006c14387b506f10df657083ad17210de656b83ad17150a1e00d91372a5506b64b583ad28a5006e00d81ad226e25ac1d69526835b1ed400d412796360eb45dc41258cda317200dd137035a2e7467c84ad0036049489b813f19de0e9450c931900c252e41be4125a26e1e2409f8cef003a0e9435a8286803706b489b8b9d19f204fc67784ad003a2a2c5ae8bb1074a32fc146801b162208940928c9b186e15f419891a5183d0496256828d19ea32fc24387650c023a1cbe8856317622d745888225051a007454595ad11263eac63a88490136310c75a931f09d9006e0d69137197e335c2af889b173a33e409f8cef095a007467e877515162ec45ae89f513e20e9467a848716222ffc1128c1f066206342ee88cb119e215445d88c710de4fbc2cf86670cd2472c092812700363d4a0d6d137035a549a146c78714324c647be80612ee506b660781ad09aa15a4146931929724e62146cbed095a303c00e81ad09aa0a341d287890eca05a4930963f28461e242b4816906f20cfc9308e5b18c226a4a21936109fa13ecb2390b5227210445e0807d030d13566078765035a12b426a8787143219ac98c80611efa45348ca825f072d135689b8c1117da303c31d84ad186e00743b281ad2a02089426a86031d0e1ec454d8ccf195e530461544d5895a1ec46678c851a1e32bc2a3844b0da654c426a463b981e2fb4256801d035a1d943008e872fa20e944a78787109218ec27692f7263e246a424c413085205949ee824c851b1d9c300828c8d6b1f847ad41ada26e06b4a9342878fc205a498c838b1566508c0c041ad874a30445f684ad181e00745ff81ad0d6a212433682871832254cb6586932f5a42b24a9cc1918c25b2c4f14849895a30445f68c0f035a1ad41d288491432254c98c48498d6a0e943f0884892a711cc3fd837d86fa08f2424c3a52d0d1ad63b286b510921e1c50c866b2632443ca5c8e9490931ad489b801d0c7230dc1d28bff1136212460c90188d6b44dc00e8639186e0e945ff889b0d6921261448ba08d6b1934336933112c259ec0b2904709e609d485a9062835b12b460783a5035a254c98c96ee835b0e945f69137095a303c00e8bff113618e435a81ad050f1e1c42441ad981e19b46088bed226e12b400e889b0c721ad460c86930f62118c5b78ce9153630ac0d68225050d3066336914d2cf6258427f816501ca03544e0d3bd2bed1ad6256846f0c1a4c4c35a8a1913824534253909a8de31bc43798e28981f44dc6074c11a26e4932607c13f25492e7689b8ab8851b0a349864ab98e4a52ca4d6c53522c125861069442929f158c300866d26ca2b8c2c6911e928b13ec8f24935ad0a0e4401180331b8d0e6e548839b17711fee2308473223d0e6e0958ca482b745a428d413f827e19f41cd802f003e056c89b9755129e09021cdc13f0cfa0e6cbaa87fb2d8521deaa3873c873704fc1cd9755100a0fbc06189150dae04dc3dfcb29277e3d8c05f865f0f2742dc7fd451984ea419a22cc4590a310e6e5f6813f01860fbc1ae88052eaa0cd433e83a51c0e04dc3c98787291a46dc1cd82412476) (ReplayFast.packedGroup 6 0x2c7a2b9c3f116620c948bf448f9faa2dca1e3c3af20ed0df668787b116ba33d2128c2511e162a9a128cb29184a2a4c1e38ce1031a2eec1be8d010036123c898829d154209421e3c3c707e228545a588490e9e3dba1e3cb29184a2eec198837d1a022a4c00d92952c424724428886504a20a748659131078e06240c683fb19c25e043ab875f244909465948c25003615cc67088751c1e094427c818925ee1d743aa86fb237e0fecb2983a28ae72ca4612801b239221448928a93031a46fc2b986fd09ca177c3d38d0e8ae7006c5948c25152606348df83fb23922144892885b0662198c3ae83b52b1e5b6c663966725ee157c7cd85dd0b321d2a247c229163d0df65498b29184a006c50a87650cda15cc5dd880706fa331cb1f848f0d26445411082d519c22a840c69052891f006c50a844908de11846538ab51966298c670437d95262e14224846708de329c1be848e970b2a4c3499115044233848e4818d0abe214489891250bc30a74b2a85e08ae70d74061975508ce15ca403cb29252a2d9c58f8a93184a006c50a8bbb044a59ac4288865170a1e8c403829d27c644c493c8189031a338488a97810ff61d5c1fd9224900f2c7c00d8b67177659ac4289125044a19b450a928704a21394670818d100e178465385590abe2e2a5c2cb1f00362ca46128b67177659ac4289125044a4a543368a15170a0a74943825109ca33840c688070bc2329c2ac855f0c1a2e2e2c69351198e4c7c8f14b85963e006c5948c25044a1d94898818d1ede33825b9c1bd01362f145b34b5d9a1e28543d78d0b07761972598cd0b0f5e343a58ac0f3192d259e4b39248877b0ef426547738ef61dcc5fe4b03895a0d72575c7cb23f52b86528812b17b52a2e2c98a8a95bf42049dd907f01423b3a56bc3ad16e52ace1d383ab17492ab658083a915592a2e25891c3111a230c2e94a7f8be25daa53bc75b0eba0482534d5631e7e3cba014d0eb0051293e3938550948b204c4008815233204348a081930b2228fe2eb8638941b10d495b4a01836a3b3a4f8ca451659278e057868e936308fc6bb894192822cc24bad61f1231250648c8b152c3e2cb2498c40b076a2fda48ccb19162a2d8a2b8d3d121ce440a1bcc01b0ae20de247dc01b17960e9c56b48ef83ea42ea2a0c66d290a0ab42a090ed14ed2266a8f9290876f0edc8d2402b8cda00ac156869311de0944b1b4799846e2092377c4011ff917de753951f188917ae1f382ad064a07349f09305286a223c02c82130686443444c93fd14ee41a22b8c3a912310e4e00d8379979e2b7c1d38b8e83ef0254a5281f709fe09ce06a80e3128107de39e94d103ee17ac3b28273291a47449aa8e87258239b497b818085ab08e4118803884e707dc2f587651d0e53440fb85eb0eca1cd4377971b24a6474496092f7030907de336868f0cda1a344be80950eca07dc3d182d5282617dc4988a010eae1d7c47d8571103609ccbc3837927ea4a040bc84e086f31d7c3ab82730f460de43ab938722324b04a148799072627fca6a48ed94d258421c9c8ed1d063a4c1b483932c2923b647687b113222a6a476c8ed15150de63ab938722324b04a148799125653520fbd4a5012a1d94346806121aa1cd429c87a505aa17a440d90b506f2547c212964b0f1607dc1dd89750ec126a613e82931c2d1796718902d04fe41b21bcc81b06f10b5603785e526621d9439a955f0dde0b543798f6b27ba0fbc4d481f30c6e4b041cc94b90ec2547c3c549a98a6e025485a497d8e6a1bbc29c868d1f0a1d948908f5c92eb084479a495381e601ea4a8c10f234e44d2136c2071f7209b48fa494fa81e2862140c2811bd524d624a8e9c888741c420c87870e2a5f1c3b3894f126a110c27e92d91769253ebe384f7126b19cc38a927517ba3d941fc80ad26bd246e065841891770eec57c44d591261cf426a87348de306844de44d581261c5c85a89bd027707bc32f40af917604ec05793112829065e44d8419032d072e3b48e86832f13546588cc48277083c09d941500ba0164449809303964e2c0cb84971a4904ee45d92b7041e024c09d96c1277e1bc439d413b9176024c10792b708ba01849c5873d270e072c09d823c9177007445d48c79f621cd245dc35d047d224e10782b5277e1c6439c486f8ab62832424c60320be4252403c12b031a399ca4793248fbb1ebc5fc47bf844e2b123b8c22b25691c763b290c88dff15847398449093a18347b892a719de314458886df0246441c5d882290d1223a442d8b3506a6006c5f546b38b4e168487846698a124374403458b8a42140c489457d8fe6221c2cd852f2f824fc2296c04300ee30ec0798fc689ab32c483044a98ed2469cb2f448198ae1ebc62d444184f238b21d9c02108810c16855858a829b018c0348e32827f5ee49c94031a06214bc81c401b827e0cd41d28b1d003605343e0401b8766006c06d80d7012a00c401680910cc21acc18243b3827e0ecc7a1801a827f006c6ab801b027e25f44a883ad226e281a00dc48100360e94316436186c20174119857d1cb90d8619a876906c208cc11d857d1251120629684a900361354240823b2c3515ce11d8137285d14b61ae801a89ab5d5400d44a980360e9419a93528903006c1d29755100a0fbc0618137090210ac3df86d68903006c09f83b32549049e25483b912fd)))) (q (q (ReplayFast.packedGroup 6 0x3f143298b4b01d249dc3ec87db102e22ac2a780c724e51c1e38390310206009c5a580d51af610d426b96810946168496d873b11311c1e07f8ebd1f8a40dc013903501d21c1c81789070a02141481984372f5a29fc2eb8f89036a075c48d91c103263c6c08688289237194c3ff9178920f40d42918fc501fe3af481b802716962cf445288a31116225c3ea937d1e3619a4004848911ab165c414c1751e8d19a607f8ebd1f8a4df478d80e901a2027c33481b1036a175c384c93d1f111c1e7e280ff1d7a40d42848b3d114a222c44097412e6a3d1c0ba8f1a8ddb3e24375d7b1206519a607480d126fa027c6eb8b30880b0ba481a42ed81fe385481884490202408c81a8523169640ec26e923926121f444558e0d30ed0316375891b0dd902a62938a4e804f40d481c80270c9e3f12013d039018a40c40138ebd1f8a021c03490350a4a2d2c07481dd015220a48d485d91c2a040c81182e98e6240ea054c0a9206a14945a584051c2a040c81182ed05d240b480f8b5d114a228c44588970de640cc21985052e7e28bc274859b1f12175c7a383d9035d10160ee90350a4a2d2c07480d50bb2229446a854f0aaa14042828509206640bc7c285d7120d02a681a8525169603a481e80a92046040c70a840520661414383854e880b40f40549023020638547e28069169640d42028669121a1c1e2ec88a48cd302a48118fc503ba040c70a90350a4a2d2c07480d50e0e1c24334902f0bb2229446a854f0c4a14042eb8f848bb32d2c57544059c2a3f1404390351696033c3e391fa8153021c034903516960bbc39688291f89009e062903100d240e45a590350202408c7e285d920660234013903d05de1cb44144027a0663f14080902301fe38540349035207214945a580e90f8640bc2028501015214542a7802711460bb41748897205a407cb7397af1f111f0e2c588a3112e482a202d033011a3f140ee8101204603fc70a8069206a2d2c202901f05d21f0c41486950e4a6212202c05b1f8a040481180ff169640d406689b3080a0b4c1078971282a02bc81d92392cba1cc456e845d2a6d101670a8281080a3f7a4d9c1dd01d248622ecc101204640d42928b4b0bb226ca549c009146d17667e280ff1c2a40d45a580e915262d9a062d03916e6176481980c51d7a2a4e0808a92818b40e45b985d92066031470a81031527408c17782e9207a1bcc80f40c58bb240cc06290350a4a2d2c0748d7b1f8a2a4c3e387cd0fa2234440b88ab0a9e155428085b70bae188c31285910e125e1c81e92db206e17ccb9d81b51f112a4e5a591fa8bb340d42928b4b170a229445187cb112e1f542ec90230202040c5508ebc8bb32d2c81a8d7b05da0bbc174902d207a407c5c58ebd0a0a289c7ef820f0bb240bc0308b911c2a2e5c5498fc48bb3503493b85d70bb206c42d68f88972f0354066843509ae00e425290fb0d4e58f25c8d17d1df12e2e5a580ff1c2a485c81d4b85969640d4074854f0a0a3af408089b320452dce81a90390a4a003475e80ff0202408c5ae8e151f8a40d45a580e916cf018c45288a10f96033c001807696bb2d2c4d99034963f165481b400d801a3f124d9d877207500360439035207214944d98591163e21ec067800d16ba40cc28284ea96bb018c70a808121dd2c7e5a5903501d21f1c450854f0a121414817903321de135cbcf8e14936740e40ee8087206a14945a580e913662374ae688a10bae153c2808505163d26ce5a580631c2a020432f89b2969740d481b84cd899a40ea598cf1b16432ac48194b1f8b6e40ca55ac1b925725c1a558c1b1036a3e2408893f8954f51347c44aa1a3f63852549d37d1e352486355892081eb204407a924094d7350c3d24a638ad244d250ac01b014e2ac24e2c4f30a352516a408bbe9017133c7e6430d861a02546e5474badf621448928865264a596499545c9ad464f7a2b9cf0312924ada247c1a52be50946598948d04a10df6189952d044a4362128caa7091e15cc5dd825117ea0cbc1be8d012c42172463e93290e9517269948b310ae62eec1be8d012c42123c549825117ea0cbc55a835110a221944058c250b92343c670818d2389202e4058fe118f9202e1f3857306fa3404b10825117ea2eec197848f0e96201e3b386070f491d2e2808ca7156a50741a894db10b2177e3438599916a545a1bec59919c23f8463e837d184a343c5b3848f1526026c3b28573177609445fa8e870c0e329c55a85df107a1ebc6858b1f044a2c8416545df8aba0cbc42a88b12bbe0d44a4a96d286fb2d9c2478a93013615cc5dd825117ea06342ef8607194e4ce41be880a8bbf123c549825117ea196c68786150802449c9948ca68b3317fc9b78fe104a22d9c247857317761d943368a9318fa3eac04d9329156a004472094228ae70944b4883370776505c4ca83371a1e0fbc3b4848f0f5e342c7ae84d52951123e8948aa686fb2154a968b1e84a32ca461282511c0e2eec1988d0f076a0fcc00d8a15218e2ecc21583fb08222cc4192911706522d9c58f82252aae46fc4288189224a20cc83e8a6b128a47946538df919c213944e28cf484a32cc45948c251526094463e837d17760cc42cc857310a2219442c880d091e06346708d0f0f623d8c67a459986fa2eec55a8d0f0f624ca467a45738ae62d9c5948c2506fa2eec198801b2aae) (q (ReplayFast.packedGroup 6 0x1424014902e832b40d400090391f8a193c2928b4b01d201140dc80c7205e00a4aea809e8053000c81a80d50a0214147c29032800f477c97140038bae000c0038f8900523af407ac1b51f8900a600080270ebe175c00394130bfa3e2400181b1019a3f140d98f1b0226015cc0d84fd2255001e00181b1206a000481c8525004e034408e93cf034e40b41ed81e9203e001c75e80ff020238548118fc52436193c006c8172b51001e013800303624f3c8168001207207a481a80e91f8a193c006820080073f1481a80012072149401380e90c9e0774001902d00523d1c0038001163e40e2063c5092baa49da001c0012072077481a864f00063af407481fb001b000481c81dd206a193c0438525169603a4408881911a222ac312854f0f52141481e90330de6494400688dd00d240c2001d035000240e4292802701d204047e2864f000610a4014c1dd241a1644003c62311b620640fd4003a06a000481c8fc50c9e03fc0748f471b0a20543e583d68003009c5a580031f8a168c000902f000e385402191e9000658040638ebd1f8a03d47c481b31e36015c0138113000240bc00382ed1696385429687c710f600a481a80cd0bae5034819843d22564dfcc0d40f5800240bc5a580071c2a14b43e3887b0052009c81a80d1023a06a4a268194818f00048178b4b000e385429687c710f600a47e28027206a03440da83d31f1240cc08e81a90bae5032003c02900023f1401380d101fe3af400381b503723e2478d811d25da06a4028937f02a500a6000902f169640d40d880c7020603fc8118ebd0a1249dc3ed88ab242a40f40148428818f06c4000902f004e000c7e285a31696385402191e8800f0004817802700063f142d1903501d203fc75e87bb24ed000681b80f51c2a03fc75e81032046009c0018fc50b462d2c81a80e901a2194c17481b1036a0f4c7c49033018e5a5429080a107860f6c0008007053e407a174c0f51c2a03fc75e802700063f142d1903524e6206445582e90b4210d421b90312066141459e42e9a06a3f1401380030b4649cc40987d50ca603d470a80ff1d7a040c81180e925de027c17485a78a0a10dc81945a383b60764816920d1e8d168607f8ebd004e1d643af80cd1af6011c0228fdf1e36044c8d840f580e603d40c243d3837220a21c6d2231f1103d60398187004e000c068811902e60cd419f833d241a40b47e290351dfa40dc819808d0a4203d40d898152706580207ac1db206a49cc07a8815204617640808ebc85d3009c06980cd056e0afc15d8fdf203e084403090ed056906562eb8194818f009c3ae87590ebe034c6bd82b70576168a001d0350b22000c81780c71c2a30ec3e388870fe647dc81885a9206e0ba47a34195a81a40ca063c003205e16440138b4b206a03a4068810301fe031c8118ebd1f8a40c404385090b5240dc7a3865300ca076455a8d6b1e3640f402881950fae1f648cc88c1102e45042e78d851f1215d40d892ed28c506560138759206a35ec93b92e3036206d415d8f89203e0f4ca0840c7800640bc07f8ebd009240d4284859123ee222444b87d50cd1000e2c890350006031c2918521206240cc2d490371e8e0e340ca85a11f89168e4f2901e8b43385481a865307ae1f1c3e687f3102e23f48a093c7020e1c347c443d79c2a2d2c8fd89531d7a040491c438da06a000c29190310b523d1c81b80e9071a38541748fc52332194c40a89f2800740dc00183d7071b009c3ac875f019a01541c685b5086a43b488f9156871b3f1407f8ebd00aa16440138b4b206a03341c685a9206205d478d81b9008a252c819843721da455a1ebc0030b22009c81a8e151f8a16847a3838d0b5240c482788170b46075c7c483d722ad168e32980e90401168681a8fc50ca603a40ec922f05d33f140ec8591169640d407488fd000a0312001cfc5205a000c70a8195820610a2001c1db00063af45a5903501d200f4062903680072d2c81a80e901fe040470a90231f8a076c81b80c5000603d2062c6532e3d009e81a8027018a06546bd85270a46148481e9031206616842d38ec6832b1bac75e90370e0e38547e290350ca60404811819505d260320cac0c50b22246c8178fc50e0e38540139035019a35ec002803f00823c6c7ef81952062370c7a385ab0b4625420cac0c50b221bac75e8fc502021c1c70a8027169603a42d48f472472076481040c5a06a031481885230dd63af481b87071c2a3f140809023004e2d2c0ca8a37000603d43e7902c81eb018c0ed8ef101e9065681a90371f8a194c01380e90f9a205c3e7819520591f3e06a96011ec60b7a062c91b205e1c1c70a86eb1d7a40d40809023004e2d2c21a92c70d2a40ec91c8731242e1f3c47980c4923740dc3838e150dd63af47e290350ca604048118b4b0a5a1f343e8881711562d7406395a8920f148481946eb9f8a1c1c70a803d206e009c5a590350ca628dc3e487cd0fa21f5440b88ab228a3e24483902f1236140428286ea92372d2c81a80e901a24df404f854f1e36148459049078e0e385481b803d169628dc3e888ab0f921f5481a8653004e034428492770b164df4598482995623c6a383d037004e2d2c81a80e901a203fc75e8fc50ca61c1c8178509105206c40dc81b51e363e24558893d2066175c2908b0f281920a607f8ebd206a1c1c8178509206e) (ReplayFast.packedGroup 6 0x4afa089c5c31711031e17380e6800740d481b829f000503162828ebc8007031c8179037206a044c2568fc501f6000c26b817520623d1c2cb8523001b076478088870fe6122400b8158800740d47e280fb001a40e4063902f022612b470a80c502ba3af48fd8143030a1f440f988ab156240cc290800282bb03ec000893b0a02144481985210a9e229445187cb112e28dc00484ea818b385481a8fc5001a40e4063902f022612b40d881431d7a03140c2414381f600f48fd87c90f9a1f5440b809f275a451428086ec818b06c470a800d207240dc81a8113095a07047c481d724e6205440987cb100228dc00281930bae4404270400da06e40d408984ad0c8e149400681b1018a3d1c0ba8e1501ee3f140ee973b24fa205440c87cb115647ecbdd854f1d7a3f7c28093872471031600681b1206a40dc08984ad03ce16540a18e15018a1fcc0ac8fc5000a2a7a0a1c00d036240d4063902f022612b426b903105323f12006c00d1f8903162ca84ad207603dc29286470f8e228445e807b0aaa1b8c2e9400da06a031c8178113001a40dc7a385950c8e1854256818509ae40c42d8903b0afa2bec45e85d311421b8c486400d83ba40d407d8525206e191c063902f022612b400081751c2a00342a7850126363af401e80c4801b077400688a6818f40dc81a8113095a050c81c86470a4a3f140638f4702ea385461d8abf0fa206c4455821b1225031e0ee80fb0a4a191c2ca83d70432188c2eb80c71f1204349e992690ffa06c4455821b0a9d031e08880c7043606a42a781ed114a438c816919908060572063c1b10382031c75e43d781f6235c46d88a71032153c1eb8d8482873f14224811302863d1c0f9817509b614ec95d4143828640d481b865301f627ca0a1d0350812086c08983db1c2a055481b865301f612b40a180011af620544098819111646643ea88ab2e82153c2ab90310a4e1484392903d206640ec04a843d0e6242dc811839910e207bc9d88f89056e450497185911d7a457cb7e91ad0a16606a204c1d9206a40dc0d8927310261f5493b8ebd038229147c443db82aa01cc0c243d78362086a1eac24710f10bb687c91f6853303ec327857d1022361210dc0010a0214240f4c93b1d79044e089902f206e0bb470a84c92b7e044c817800103d24f9481a8ea50c72175c70a8c3b0f8e21eca0690330a6e595c32041e9a0724f943c690371f8a044c817864b151640c4877903303d238542648c410bae424481a41e9822640bc0ba8f47206a165426085f68227000402f8113206207a481b82992072164c10d4299828607a481b8c37022640c481a84b50bee23543c1942a83d316440899031206e0a6470a81e90a0240d47e28523097a2cf4452888b0f962a4c24441e9822640c425e814300025bdc21b903303d25cfc75e888d2636070440b8fc503623e240eb927320690a6602f80010105086e2fb84bd0435044e02f81431af6478414c83d502260f5c33588f52c7a1dfc61b903687af10d496a43d586ba605214cc14300be10d423c86111af644620a1c143053206121e9c5910b2a128c29d9038864f0a7c81b421f98761f4445587cd1186173c2c58591043d0a6614c82ed80023a920a1d037206a050c26781751c29050e81b903505320bb481883d52072191c0a18175064e38541e990ee87ab4b949bf9100864f40cc81c83271892526cba743d3a06e40d426782ed206215d42c885a92072191c2e788c11f8a20540ee95a885db40dc81a82ed053e0f4a176c2ed0ac240dc81a84b509060a642da87812b7d0f4e1768591206e40d425a85750b9e05d4461904f1c290bb681b9035096a0a6400085f70b26165c81c8f47028e050c0f98fc50ca626dc31c937f0c0219046ad85370a7e10ec5778900853f194c7e24299895a40dc81a8575000240ec49f8143053e4a9c9f2893b1d7a0bb424991d507a6230c3e691fb1c2a135c9bf8fc50ca64f6414c43d38b2235ec2e785d10c8e0c64359903885db40d40008143254e24ec75e80f127ca158481d84ad206e15d481884d909c2148c23481751f8a3d1c49186530d825e8c39288c105d90a7e0a1903b095a40dc81a857500020a7c81884d909c2148c2328469263605d475e8fc51e8e03c432985972f4632e457d88c10db20bb64528554853f1e7414f82e988d24ada14fc143207624fc81b9035053e40bc271937f1f8a194c174849523aa0a6430688630eae145c4268acb0a3a18e47fa91ad2072189c8114299a5f616dc7648c7518e2032c14c42e9af0e40ccaf8850315ca31cc63a429f828640ec2569035000211942c1858508b64c6c26b8ebd1c2a03c48fd87d111560a7cbc396fd206640f428280a8853f12b470a91fb0f9a230c49f8589206e15d46bd916f285640e4323878f0ba9087e87790328437020c70a41e9897a564c8fd4195af8a087a050c2b7014100a60789807013d009e2848e46800714142a7400180063af407f8e150202408c00090391f8a077481a864f169603a4014901f004e0b4c14084088053077432785252506486a013c0031d7a03fc70a80630202408c00090391f8a077481a864f0a4a009c3ae87590ebe03a40698d7b04360ad44f283d51f1240b404497a68007000481c8fc503ba40d43278525169603a4014854f114e205c0fd81951e363f1400180d1036206d43844029a06a))) (q (ReplayFast.packedGroup 6 0xadc04b8001029658bc15e409f83f20004c38809e832710dc9f485b6813f40d40fc903704ae06440018f1b008a40c404f850103be04c43f487f10ffe23140c990390b26191c2e74193886e000c78d8a7f0325077e04f8501206a40c40fc903704ae10dc04a80010aea4e9481d825b0b26165c81c8f470a6e07cc33680e72d46408c39881de84b740d412b81f9013e1404193903b0006025c12d87270e6240f4811932310e220ac3178fef14f1096e81a90310a4607e481b819101e2155445288c10f1e174a04fd035206240dc07880031e36011404f87db11562cf47e24257a06e07e481a80f100063c6c02280012066141404f87d70fda04c412b8e1504b612b4bff425b83f2000c78d8045206a40dc819850504ae3854078809f0fb622ac29080010a9e16ec4a598712061095e267815c82873f1481a81f90cae050a10dc25b0fa507e681a902f03f2130481b41f9a06a40bc0018f1b206e009e93b87d70fda03c42bc9265002e009a0f4d03501e2000c78d8045206e07a481784c10af249dc01387d7002e0dfa0f4d0370e4a40d40018f1b008a07a481985050a42133401441e983d210d481b8725206a000c78d8045032207e481c86470a4a00a4c0685011c2a16dc02a84d727d107e60f48191206e40d40018fc50ca6050c70a84d702b206020f4d0370e4a40d40018f1b008a40c425a852300521414819843703bf3f140cec52300063c6c02284b500521414819850101e2194c90e88a7102e07ec8a281dd1f1229fc81c4193af5a3e242eb91c11f89052e70a8fdf20460a041d0406d8a22000498d800326ea0004288931b012a10dc9ed814b00b611fc0368605264619b4b9891ef0d1d01b6000805b0a2210dc23f809526364f6c0c9819d0b6e4c8c2d893e702c601b20cec19d05aa07064b6868e8327000428893db086e4c6c0018a7f1005064625680012ffe08620acc5a921dd04de1819023022b03e40fc4111a386567c93241078b2640da054c73d24a61a3a026c001009a61c402684350c8a40d40018f1b1c2a00fc07b80a90946038c28f903b09a2602406240f58a02141423c805b1d7902a681a8e1501ee000c78d803f0c8a0004256807720761f343e8893f102e22ac05480c50a3e149c92f92492079031649f80010aaa61dc393902304ae40f2054c6450cbe017e0018f1b03e607bc7a38fc51f1206cc6c2404d80063c6c8179035000240dc0268f4702123f1432f81d9150e06e40d98ebd1f1207bc97e8660809b44a432f8fc5205e40dc0018f1b0af2061c026903b0f3a28cc53986dd256e29b2026c1f300063c6c00081b903663af47c4804f016a4bf4b9c85168007000400181c100be40bc0629031009a3d1c087903504364ca40ba8e1502b20a7c75e85250a42023caa7981b207240cc2d4843d157650aa026d035009a385408381111f120314818805f205e35ec14f8c3b0a4e1f1c81e87f322be16448a0404d820e064c0888f890006017c01a8033018a40c48179037038235ec09b8fc5206a197c10d80fb207603d48af92c7207a1a540c8872701523f7c452804d0cfe466444088f108ae45042df86e881eb041c000800303823f140888f890c8a164407a81151d79064e02f902f206e130481a4107820e3e240ef8fc500be40bc0e080030c8a000481a821b01f6045475e8049036a4a6208acfe11275041e083865f0005041e0488065018a40c402f902f0382000429d81ef289a24f407390330bae0b9c0468fc503b240d429080fb2b91010e0218a36818b017c81790370382000c32284b1018a15d43038587022a041c7a385972f4622f444387f30afa5cfc8a09039154e40ca083c003018a017c9bf8575205e40dc25881c10c8a0004a4d8fc51f1205d470a804301e601dc3e487cd10fe205c7a791450a0207a2062c1c10006000408380c51d7a553c0c98f47021e4aacc0d4193820e07040018609206e017c8178597206a145c1768f890222513432f41078002070449d8ebd018b031481a40f5a5124512062d03700be40bc25881c100061914291821b01e20a7c2a78e15114a05d444597411e8d017e001810700be40c407a80c52066054e505865e81eb017c8189037096a40d202fc003020e18242c287a300be070421a80f508fe6054b30903b127e054a062c1c10002041ca038ebd000640dc32285290866031470a81751e8e165c7e2848901da1fe2062c5290382000408394071d7a47ec3e888ab018a40d20a9d0af02a50316001864501ee0f54062854e82b340dc26791fb0fa222ac3e6881701d6070400186450a9e14942909039206651340c98f88820f198400140f5886a40dc0e080030c8a0004083810f02223d1c7c481df01ea3af449d903503ce0f4c0ac87fd11560f54bff8e1487ab070481a8001127640dc001864501ee133c14c41e7895a135c70a903b01ee0a6445287cb00f60f54b1940f5821e3d1c0888f89086a000c32283db09ae385481d903501ea079a1edc10f1e8e04447c481df020e40dc001864507a605648cc881503250f5e6bd82da853f07040018645043630ec90189128533140428889070a9d050e07591fb02861f3481c88171e95086681a8e15099e40da0f3c1df007a03ac268815d23f6140428287c70fa240cc3ff88ab2f6a175c7c293230a3e40f43938554838344a40014193a28a3f120aed1fb01d6) (q (ReplayFast.packedGroup 6 0x1b481a4015814240b417d81db001e40cc04680031e36005470a8063007e03cc05ad15b146d005600a902f014240b417d90372072000c021903100d240d40ed800f2066023400080fb0ca63a840ff88ab009b06c414c931a8087135c0264015814240b417d81db206e003c819808d00063c6c2bc80431c2a0054032800b1e8e030475e80b5018a140c81a40c5801e40cc21880031e36012c229887d110621ec3f784e90262175c0d881b329363e22060c5071d4500560079033011a40dc050902d03b60bec0218e1500063c6c00a80b51d7a03b42838c390fbd02d62568ed2802b40dc050902d002a013e07d9034802b003c819808d03b60bec0218e150862000c78d8579009646a43ef93210fda22048d5881108a614042838ebd009e4becb7081b1056e04549329023002a4f14616901e8087018c26480f322b6010a050d0372072003c81980031e36000481a807701f6194c75e808f216e40f40508e15007e1f0c2678a37301a40bc3e387d10e5a016c41888ab20460a6405b93c5270e0adc80f8fdf041230b2050d037206a000481c80771d7a023c85b903d00da03ec32980a12062003c819843320761c9c9ca888b114a4872050c001011e42dc81e81f5001e40cc29d80e705ce0c04811816b0e5a22a453388d9205e1c3c21a84d7253501b681b8003095a130425a902f206201369728180808b3b4c70a4031a60e18e2014d2fb28165b8200bc4af0a464fc42cd87fd11224a8a007c003002e3af4014804f0062003c817851109ae064a007c0a10062005c75e8029009e011481c800f1f1240dc0018f1b000202d4288858f206a40bc26086470af201b42e785d50b221e3402680c511d901b60018f1b021622fc8b280c524c900c600b8ebd0052013c0229039206e000c78d80012062164c01880b50a02144481a902f23ee3924b9a4031808a40e481b90310b2600c40018f1b001e3e2408580171d7a06c4088902f00da144481a864703c6175c81d93230d321ae47088cba8053011481c84e5005240d2022c045002e3af40018f1b206e14448178579009640d42608501001e3e2408580c11fbe031c93287f1110a40ec33f8456818f000c78d80c583663f12060c045002e3af4060851307ad03060018f1b002e3af40228511205e40d42c78501001e3e2408580010182028405940c180063c6c81b85790096130402780591c2a3f7c61d87c910fe459422b813304562a72022c0031e3601148178537001e3e2400b8ebd206e0304012804f09fe38542eb84c924463f12060c045205e005c75e8001016a02860d88fc500063c6c81b800f1f12042c0eb8a872069011600b8ebd000235ec9ed8a0b28124c6a007c0171d7a02540018001001e40e429b85f103de039c02281b1289a06ac0198021023a505c059932f054a0fac85b830113d64c12022d035206e005c75e800f207214dc2f88f87205e000c78d8579009601147a38fc50ca6515a022c00f2072005c75e97392d06005c75e800f20725ce47e281c50be206bc08b85371f0e40bc0f78001012a039c81a9037009e011428080a105621e4c18d40a18982000c78d8579009610b421e8453206222044528b3c808b005c75e804f206e40d400790391f8a194c2f881af022e14dc7c3902f0982000c78d857903de0254b70976b1df610b4818909d01821644246400fa06a005c75e903709ca000c78d8647005203c47e281dd014203ec0fd88151032466445597451e8e07ac08b800f205e14440c8890d008a025400080c501cd003e07d864703ba07ec40c88ab102a1fb4408809509ca000c78d800109824994486800b001e011406380ce81e3005c75e84e5206a00a402790370c8e149404a80031e3600040d892fb0a021444817804b0af21304078854f114a222c8cc88811182470cba2845308ae17548188f47085a209c29a92f70956447c20a40f1a06a03ec7e240299c2a03dc01440c585ce013cb708039056e0a9c10293e7203e0a840e381368143192c0018f1b085a10dc21e902f206215e425885930181005e0018f1b002e3f1204fc43d0a6a43bc87d809f289a4e8c0d4409fa6f243bc04a803300420474af6407780063c6c00bc1b9002d00a681b903300063c6c70a803f206a133c323852500ee60343e38887008a00a48178579238640c4271821e808b40cc29c872b207900a681b90350c8e3854267852500063c6c01f80770fa222ac2a785011f0a175c70a9037206a133c0018f1b007e01dc3e387f32e8a3d1c01487d1115623443238525301a011481885930f5e1882022c0c5207500a60018f1b03d60e347e24017802e086400b81431c29005e0fc801700c2000c78d809f02123d1c0858f8903d607a481a8045000240ec04184ad1f8a40dc32980290e4e1cc481e902310e20c0c81980a1065500a681a81f90002005c03080031e36020c26b90310a4640dc7e284ad008a06742d38028802f07a404b80011fbe005c15b82bd057e58bc8114017a06a03c40018f1b008a02743eb888b207607e40978055013e042c7c48091002e000404184ad09ae3f1481b90310ca64bbc291848b03b6077434c902d216e40e2097c1e90296385410c88fe813f000c78d804503f2064404f8e1523f61f248b2812f069204c42ba88ff056e057428081e90296018491e868b03be408c15d91ed203d077e00096f08297) (ReplayFast.packedGroup 6 0x109c2128311074a0a52083c107166504f609e81512c3233420d1c501063106861849676833b2ca420c419396c2285c85041918cd64c640ab93f282e331a404d8ca082db006ca38416b92ee249a0abd6990d1d05367d18a011f9d052e52180db0c85050e5708b7c826f1e8c1ee83e1068a5f3a09ac76f227904ce3378690825f1cf4336812f0eca18243d2813305b2091c08091190d2211cc05941338e7a04bc3b286090f4a0f9c9608059215204bca558609138a355c33696bf21b6039c0f981f50c66146c27c90e108c211cc237873d1d1660043b2951f07323c0c40d878b02fa10e4b1e88f7284504be097873c826306343a5412f92fa355c9a48717216a4cc4336868d00c21bf416693bf1aae59744de835d03425862090c40f23ad0476693973080b35a84511405780ae016413541158eca39aa052d3a916362d941128bb880d701ac0524111928235a2085d12f276904264a09006814b180c27c95d71c1e21d437e86fb091e068c3ad88330bea02942b841078f7e2fc207ac7a10ea60f8a035c4f900d6180c743406ba7a21d44b12931d00d60f64301890102021e84213406b8c060fac08380f51ece0c9408482e505ba02ac0358738821303d430183eb0f4a557c20b810702120b4c9e84109864a1d4c1f58e4d05c2322405593fe81eb041c1f586030be213c408487a507d61d4c19296a91fe20f8c85d80ab01e9042608384f509e217c404a83eb006600841a28b492d520f8c85d831f01560b94301955f082e50d2083c6030bf22bba07ac3eb05c20b9428e82a9232d03c600d8bfd0fba006c5fe87b117d6006c4ce83a50cb903be99882330032269c26f90ae81d7006c1d291d31e0e108a067c0ed01de3f2a063c8cb10d2596a062c66d04b208c411c8d5909fa00e2060c3b50ccd029e00d80a6816f5fb47f540b5aa3e5172050c6090c160c6203bc649151d01b60b4806d00321c4c9988d5706c20e043c49717073e46ec19f823d00ba05f2036d33100321644256820d00da1a5424d954d06ce006c0a680770122024c0478095127e3b3c71b905120fe41e47d180eb2f4214a4446888b21ee3de47a8839120da07841c440778eca01b43359331041a553400c963f0936269c26e406da662495c9ea80d9041a0c5c346933124ae45443ae934c80d346547c0404d9c560132016c3f105c900669988d57003200b4029896d28621a34745820f09ae436c8ec882b129101165d88b11074e2faa00ccd57008a1a2c01689a70032083c37c4019808a119c34584d700261c4c3cb801902f216c429f8ddb1cde52ca00cc02d008a269c00987970d161c4c10780192d464fac02fc66129650116009871300be0112032c53d09b1017e0298013005e017c1f8823729fa5e341bd875d227e520c4aa405f805e08f46d087c112a9013e3b68772808b014ca17802d8eca4adc022868b08d2119c00987130f2e00b2026ca970d9a28f2016c4d7006a00b40198163010216c402681352cd2013c736404b80960002027c3f10c6a14dc7c28637230a039c15393de809b135c0b197590eb216c42b68081006a00b40298121009a0eec98f94b303de44a487f86311f52039c15287aa809b058c0c0404bae9a5682022c035005a00cc029948d263e00fe8959669139d005601a802d006644acb349352801f38742208e5280170fc4aaf400180023f12001c5910c710006000800b03ba40d403b80fb0c9e3af4025902f0006140498d81b103f6205401f903500ee3af4025902f0002000c280931b00b602dc1fc8015001e40cc21a80f508f6183caaf400380ee3af400a800300c60112001c00b206a193c07d800f206607740468003019e481a001c0771d7a012c817805b002a023c0058615000600046bd82e7009a3d1c027803f00ca40f4177805f204500fe81a9031007e12d481b403f801e40cc219888b206a00fc7ac4065886a48b429e95530f0a1a9c07385a511ee1d840b8816d02ae43b41088346809f002c81a864f01f607741f2404d801640d432780fb03ba013c811805f207a48bc0018f1b0212012c8178015009a002a02fc0771d7a012c817805b1af60bec17a902d203e4f1428a908e809f000c78d8109009640bc00a800b206a193c07d800f206614ac0ee808d126e40f42028553114a4664026d70727e2164498b90308097005403b8ebd001640d4327800f20661f0c0224015801640d432780fb001e40cc29580031e3612b400a902f009610c4281854f114a2204b999036802b013481884ad00ee3af400590350c9e07740018f1b0002135c70a801503ce013a026c4ad00ee3af400590350c9e03ec0ee800f20660004219805f205e40dc2c98f59111a222c40b88a5009a49ca02fc00f206610cc00590350c9e03ec29585030a9e229401f888b1eb1013e0d8931a8087141c910403f820e002a00ac03f146e46e49e3400b801e40cc00585212069002e81c806d002a40f4050902d03b640dc81c800f206602340018f1b0002002c70a803f01e628dc05a87cd24a2205c03580c100bd002e00a903d014240b481c80030002013c00580c724a203c4035400ba06e40e4007903300063c6c032800b00d23d1c8189035008640bc2bc8503018903c60f98180818f028481681db206e003c819808d11ba204410080c18ca640d200ac01500ee3af205ac0630169005681c801500db))))) (q (q (q (ReplayFast.packedGroup 6 0xab442342c7885a2872160c2c505820d82162c95f12de0d84b588a05031e182c1f98227058a3ab41d28089011642243d28981047e35948988d4b07b226aa162c3612d6228144b78227010e022c18882c5107a238c98a82c71036022c043896f044e0c44162883910ca449441e88e3031e0c041fd83610c1602240468a1d06561b6408086831c225ecc3a287470c2a0f3c2f189ab033e279a0c7c3610c160fcc0c789810ed21e92160c7692815063e1b084391356063ca058753265d063e21c89ab06c24b241d2818f062202240468087011625bc4af82250582101c41c8749065a4494b9189e72c26178a21cc08b01120d8496483a52262257c11496b1140910de9a7944486c3547c1b0442d8f5e28a21b0ca290f6227d2132c449011a021c045943f140a53d423789c2815b159c2b1856504ca02b401c4135826a053e00d8418826b04d420c8437029e1e3421683612a4d10de1c094ea87c743b41f1442d8f5a04d43c687b52966110c67b43618f1a08ac4d287b5065e0cc41b08b29035d04d63d68419165210b464e84370832032c00d878d0f6a549c7918cc1045604d221bc4190702381ca75442d856e19f420c842d08675d544028968885b1eb420c8b2900361e34a79822b0f6a52cc7918331134a206c67b4429875e18b21c0c7b50f5a2c4c11389fd0362209c065801b033a06bc1c08cf70eda4c5447488e510b6243c8e4879503c60ebc31680dd19390e063c6819d296606c441382b717b90d06065801b0f2a1d0c39f897a867f106450140d9a2ae10a204ac4111899024e049809501b2036c9a2433d9aae0b54b02803885cf10d4a9d42e397b22e0a121d1f105c905be12192a726fe05bc132c03704c905be12183f10ac242949c6816f112a090c24984d882df00bc6ab816e84cb19ec173424387e21d9c3d282e301ba116c2348561214a44cc95383f10c021614121802f02dd090e1f882431a9a0aac2d6803902c605fcb71826485c7547c34d82e2862b024c20a42438486084c173c2ab08290b8e5e294b282df090c171408f82de0cfc1a0842d011e025401c843d2fa9023e1c083f10ece023c2c287a4811f10b40b7833f06821d7437e809300721bdc18a8381067a1e242b0876724e2111c24f816922665f341739427011e10cc4ab947288671e240ca408f82de1d7437e8093085a0cfc1a080390f120e0419e913305ce5f34223849f24e20c5431a9103011e45ea216c14707030fc4be897d502de0e043ae856108e2247c2db935b08d650b4be384178f2e52ca20ac6f925fe1bf21c0c16f067e0d041f8838105c600e4950935a870305bc3ae927526b605bc19f8341062a566c12142bd8696078a0b7c3811cf619b433d878907e215843b3816926b60af40b7846b2e1a0b8c7c943818f120c5473d81390cf219b433d83f10ac21d9c0ca82e323a90c561f8831484cb135cbac416f8ada05bc4918415082200cc13283b5070110561a0958e88131d943fd868b12511016236845d223e1d9424d866b054a15aa201c76b1546333a1fcc20d24890dfe2c88a5f0c360dfa1efd12f07bd0f9648e95b887c31b1ca1b43dba18250cc18593b4869f08a4228834f10ae216447285de87af4ec409043d58d7a587426543d38626037a1e0c4512b6a2b1a1d8c181030e4e3c1d843b7861650e421143b19da63a4a1d0c7b103c50e7e85b842687231ecca32438da19a1b5c180959087130ed483b437f8c2e2a0a0fec1fd1bb20a0c13b8f0886f734549df4379849e0c221b9c06124d50d8620c8bea824b19b437c8125310a17221a2cec327910c9e00d8ad717bd023e047981b08be24ea18fc32f231d0c6e1ae84ad23d1007e017801f04790c5e3328b3504521b1c4bd4309ac72000217ac22906a61a142cc885885df19b463242eda5821bd2173c14702722b8c88f95a4848f2c941238a528057355c015415d807a0572085d48302150b864a7931885b30d241bc412788d2049a056c3f901590af63398b928577006c4c840e181b20382158d2752bed0aa60878e9e854f2bb4447401587760052152c6771dfd0a7e1da8e5a8533267c8464281810e45d2135c5f90761096e11d961884af12ec1ae4247a252256c51d8dfb0f2e0f0489b912315fe2b0c3ac8755164a4ca457a86610f4617fc9f58425160a02fc1fd83010c3e449c1958a8d159908e6a8f95b6843f212c51842198bca26a471d827b208108269d9812f256507fe09795be83f3006c44c812f03f20e9c47d87b117a107e644c812f298d07a6097952a839b073400d8bcd06ba2e341d38ad8839b073460181e9167e0d745c695e7076e2f3491481cd18060f9caf3876318b607a459f835d171a1ec462790c9185e214442e8857107e0edc5e6832f0eee495462a8ad9049e3b2c1b983fb03f244a452e41f9a39e037a0f4c1cd1806493c62c835d090226e42f594f8839b07341ae8b8c839b579c1e095e7039a47244288c5b226e2f3442e84010f3631547fe8ad8839b0d240e68b3f1d962b620e6d13704421204192917b039a2b64769978b07820a0208ec11d2661079eb1d8bea8393072405a41e3a9e6547c5d841e188ba28620efc66d2cf620dc27f80e501aa038c4e041c78eca19b44f191d10ae50716c1f8adb02460624c2041b38f5a2fca062c01b074e2fe2015c0c5005506bea8f947483530e9c127800082a3) (q (ReplayFast.packedGroup 6 0x3a61d383a08007547c00d80e900060532074d51f00061ed40744003aa3e000c13281d9013f0e94894812f1132197c3198631013e061c0c290250b524ca4c0a84ee813f19842f393eb0602040c0af40038006197c10d8003025e0e9412f8591003644a4a8f96e514a20ec4a1580512c02020a001d51f01d21ed405e951f01d2086c12f83930006185ca8f801b216215345fc826d1ca21cf4904809e84db0a4c85c425faa3e006c12f90bf0666011212fd51f003604bc44c85c50b7a4ca45ed421baa3e076650a80f0835b006c5b883ab0725053664f80448283006c50a8045291a250411f80bd04ca185c60040e9803606b45f5409f81d209f4137809f203903a6825828905260a3c7f48e1f24a640a205ec0bd075603a405e83ab02820d74a8f89e919ba05340778015804200520a6c35d074a565c0a681a3825e0e320a6d51f2a95050633e80bd07560e9c1d2814d2a3e2ea41f7815119ca050440e818700fe4b9c19293eb072905061f7867d074a05040a281a3066e43d4a5489a32829068ea8f83ef004e006c1d287b12d1a335a0acc75f0eb216d40b380b082a31ebc013414d817a0eac1ae80e9aa3e0c9a05ec01b1326547c5f283ad08322dd45f1836106b9027e1d28df12096494c28c407d87f60542024c3112ba1009e013951f19d1010e117825f05563fd2013c04317561ecc3da802719ce336466f84192eaa201402489a316b1012615b93cd282a09041098f0b0829010e3dc804916b2010c541802719be209c09a822b01961ecc673809f06a6215c472932700f9027e09593291925010e021804916b244a409a407d9036338a024c0430f66339c1c484188087337c013c7b519b204bc8c4400d801a09dc1489048801b409c8324009887a111435f40059da63b3c01380cd01a20354074810321024164006807d008605d400282b7057e265c803820f23da50545069668800b3f3c7a890830ca63b3c6cb80050362053449e809f0bae41fc29085050012204c4f94009912e1f54274800924cd00160ec92ef1b0a0014024881520e64664c2882a28087009c03e800d1f9e040c0698ed31e5a010c76081811d9e3cb498787d9102e4204841865324e6077484292e502b241cc2608ade801b41e401390810a463f3c08180e901a63b4c03e90830ca612d405e81751ea2165c00640bd9f9e194c7678f2d00863b0498787d9102e02f2021d0591d9e0adc15f8997200e083c11e94172779009e04197ff00a241cc7968027210a010c83c9083085e15e42588ac91f9d010e01390850106014401d97ff23223b4c02181b10435010e8398f2d210615e47678fcf1d820774325922125de010c28081a3056e41fc2db879d1bfe3bba10dc027010601448c8803b004a3b4c10d84a50946160484190071d9e1a54000826d20b242147e7818103ba192c0b392ef21865aea013c08300a20094013907924f616a40c040279da6020c02880271d823cb210dc1b12ffe3b4c10d9079004f4204bff9073010601447968ed31d9e12bc01390828437147c8398ecf0a6a41fc8408cbd0862086c93b442d8f0a058c0b48039295a127c3f290b70b5d101e061941722ad0f8e50a8ac487b30c449e143cf97c22ada1e5d1af06a50f0e1938b06866717041c9432780362f941d38ba8860b006c5e48b83074e2b3a162c01b172a2ba41d38bd2818b0314a3242c187560e9cb03426584ca2acc556426580360c9c55e40c5818a37ea0e2c7af28c901c66ab814908d201c4119823b060901c64ed8070831f4c541288f6b0e2a1cda057c0af1ad9038636394ce81170fb40cf856f0cda055c4f183e280af015c05d4089972a293404d8b2c805700ac4ac4085838a0b04199818f010a022404583c30832067400d87ad135e44c44c29755100a0ebc061935501c209920e2c333010a071411080850f5a5d541e182c513090f0e04287ad06662822162c229058a0212199c33305810996132808486c32094163c23304760ab600a9430831f0b0415680850112022c163801b0f5a26144b187b513f604bc0c78229226206744d742c7858e0cce09780850f5a0992163c1c501090b163d68962858302143d682c0855b02143d682ac85831ecc51042ad810a0fbc3b48f5d04cb1ed44fd418f831e02120e2c419031f1eb450440e18112022c30591dd20ee50547c8408d855a15040924087844a091a042d51f031e25bc1b08085130228a44af83ef010e022c9aa860713a6038442087af05922874113812f140902160428933031e25bc0448087011602341f389ab288a21ac436883f113a2034a1f9339140a274c13295790d2502360c7896f038a021449983610112023404387a51eba181c4f3880913a50716043808b0ed21d9c3d087651302274c50280e1108250fa0c7c08512660d84043808b07e21a6c4e980e110da063c4d589c7055a07147ae876901ea34bc4c081a5303604ac69d41c5938624cc044808d010e279c99288cf101e4ce44c089ef2bf2198c3368221140a1144a85418f87e202141b08089010e022c1e1944507960f344c083fb06661da44cd8f5d075e4b2c06191dd084646b41668e8481c30214499836101120234043880d119a4ce4992898113ce1da47ae4085858e0b141b0940b0e9e0b044c0818f07f6182c1f9808520ee0c941d29761079e26ac21b81c50246038491380e6879f) (ReplayFast.packedGroup 6 0x24410c809f052629a491c910503b602f4069810106463afc01e80f301e250ec18d81b1036a58a2078c3a5013e0eac0268073220a48e404880bd01a60c8c07980d104320a4c53480bf00364c7c0b993e5178610040788b8281e718749de40bd874a01340399239220a0a4c07982b705ae02f475f40f3802e0e9402680732472441417e80f30655043698f817281e70e9400b804d00e648e4149830301e644147718d87021a1d54b51410d8df65cc437c8f3d047e213c3ad913526a503ce3ae96a281e30f9ca1d94b907b902f6026803d00e60e94048821903b6027c1498a6927ee4ac478e81b5021e3e340f584ed0849024604883a50f3902460268293074a01cc91c8fc901e60c0420e8017013e0eac00d80bd06ba0054256809123d60cacad981011d7e41148fd87cd0fa2205c4558b77209657d40788a97036a026c7c68551289a148482140f1802e013414983a500e648e47e480bd06ba12b4048801b06020cac0808ebf208a47ec3e6881716ee412c00a80f1036a3e34a5995af285503c601e8b150a960572048c0bd002a013414983a500e648e47e480f3083a361c8828017017e006c15b82d7059a08dc8478ebf061e00f4078809106ae02c48c194b2812307540f692b1036a3e32026c04d1c42027c1d5801b074a02cc1ae84ad1f92024440e8b1d21ea0dc4694817514d23d2482493cf2a923e3482585950c964a3c9e9409181660d740268e21013e0eac1d2951f00fe020400a83ef1b0e005c05f801b1f921094215830105fa4abc19589891d7e0adc117830f01da4d54078835702ea3d24824810d012207b4be781c30072461482584910b2a192c2d88cbe821b03b47c692f1021a06d40fa9269209503c69a98f1d279e0e1c7c640ebab16126c92e91b68167547c05e404d809a547c05980bd802e02fca3c40b3aa3e005c1d2835d01661b0478c8019016f0e34a5940b38166027c1d5951f06ba01fc0408015127e005c00d850b04ae2c248db958b12860e3411b83a526a6027c1d58017152e037465583ef219a1b5c33085ff05fa0fec05e94a91c6a449cb2840b3813e0eaca8f835d00fe005449f801700361b6436682510a1646dcac580b3046e2732059c01506ba0e34a2094e4809b547c04f83a5009a08641b58de7220a24fc00b80b306ba0fbc00a80b72b2a03bc36040b7813e0dac6f3801b074a4dcc0b940b3802e027c1d580bf00365194160937b17861b943358401171e562c5c182a7271e055c8ae404d874a005c04f83ab017e006ca8f804d28ca0b049bd86e50cd602cc5c7404d874a48e400d804d268207c40c2404d8036027c1d59105074a48e4a8f801506ba24fc00b8b0d2b6605148d68dc9009a46dc059d58b2a81013649f86c104a23c64abb804c802f547c05b83ef00360e9400b963901d609740d64017816e005c1d293ec802f053400d8a492366455c00b81f125864d04a614017816e03c404f83ab061e05341d283ef0036292483b953f02be02cc0e2822102fa50540d995490e6a1c047b582510ef6093ca7286c7032607647c68f4920964114086801683b31b1c35041b3874a4fac0d9417d86ba051403f817c838b0fbc40e81452ad902ce1d280b706ba0fbc078830f003605348ab90772a7e06cc0af80dd004a07149e680b3163a1d7cad595490bfa116430941c5816e03c418781b302be037427e84f70c2506ce9aa80b6835b50f41318217163905361d280b701e206b41f7814d084506b61d2907706ba27e45868145074a43d419b80dd061e0fbc9e694152952263cab780650e69057e187801b074a198432f90cd0dae17fc57c954882ab4ca4a9340b7817e027c1d583a5016e1e6c0aa912129a505561d280b70f3602fc04f83ab1306055486d8425131a197a0aac3a5016e1e6c05f9526816f027c05f80f10756006c1d2879d176e0944a4686c7049e08fc4a080b681e3547c078835d013e0eac05f8bc301e20d7405f812f074103c609780bf2a3e549c1d2948d00360fbc00a908d04b6598204fd51f01e2027c0aa801b025e528a0aac01b2a3e03c40a5c4190365027ea8f80f10036027c0a0c4191f31027e0a0814b0676547c078809f003654720a0c14b00360a6400a9576813f547ca59814b0036547c07881b1104e027c44c815517e6547c0a04155802a0a643cc80ef0719053687a837b2875052e05f801b0296547c5be414b817e1e341c880bf142a03a609794f2817f0eb405f409faa3e2c0c074801b013e1eb45be41418f5a03c2074c4ad06ba006c5bf82bb017d027e1d6809e817f547c04fc01b074e0d240a68f63074e006c04f8bf9133a0e94330865f0bce4fac93781f50295027e1d3801b1cc1014611283d28007547c00183a72a4e547c04f826500060e9c0d683ab03b22e7c2de80bd01d229343be855f00360e941d88123225a22b445c8bc30c3e16740aa818500a202fc04140e98006547c04f83ab074e44a40d681e302be2edc36f87b70282519204fd51f00060e9c1d5809f149a44cc89481e301d2057e00e946681d3547c8949419173e0fcc0d68bb70dbe113c6dd90992bd21e9204fc09f1fc2547c00183a7075603a45e1409faa3e000c1d583a71786000c1d5951f058a0e9c0d681d9173e112c0d883a502be027c23b821b20ee071210dc089040608fc4a08eb283b3547c00183ab074e2f0c994815f8006))) (q (ReplayFast.packedGroup 6 0x1e7c33084190eca1d8c952419f928e00be0cf82ff0e9a1d44a018103004600bc041826902d2450c3f58094833f0bfcb62826881271a541db81a8811b024c1f5808c81eb44ec1969556815f026c1be403daa3e00f49d980af039a00f420c80af007a03d43d68389168503d6032890b01960d7400d81cd19322eb2057c209007b226401e80f50816431c01e80f5015e24c207ac1c52b7e07fc0e68239179e03d401e80af18961a6c61e855d13be211412840f5968207fc0e6835d171e08ac5e7832f04720b64aab885711ca20fc0c7403d81ea00f41c48b40807b30141ae8b8f007a07fc0e6822b03a903d60f48778815f0714a468b41039607440e6822b03d656fc0cf806b03f23e9c23b96b7015e03d20fcc7672d6d07aea468b4103a207341158349007a1de40e595bf07e63d7411f83b51ad107460e586052d11072e0ff8a610396006ca468b41039a08ac0e88c0503ab472442b88e5107e063c11c41d19652072ea468b41039a08ac5e7877900d630cc16c951510ae239441f94ed053a08e498a8f6b04a107161ae8b8e8387078c0e48a84836f0d0c54441b38b9602d20d6c12f047d042611f8108832744ec0c8c7b50579060e3da890b03c624e4791417d83a23aac0e9416b942a2dea0aec1e3239206ba0a6c9e30ae5047e1bf8a5f0c7629f208dc2792ba504665be824f156d04068e492c481ef528c725400f8006240a006c00d001d03ce231813281e319c4b5c40d78f5a0292067cb2901ae1e3407880f3019e5ac461b40cf81ee033c06b834901e60c3414640f781e2033c032890b115e44ec00d93310442472407b8c09181644442248a1881ef033c00d8065121644ec9988221239203cc07880d7115e00743d98c151836566444c400b8c12002a079c0f304424cc2079c0f3263208c433585b901e2035c067801b00ca242c89d91c917360d243b28787115e032c1a583530e920cb40b585ef0f6629540978a1914b218e422490b90af6304a079c0cf0692035c14640f181ae033c1a4828d019e006c032890b227619ac99882211aae1d943c38231077255743b040d7876a01a2067c0d729e6033c06bc35d075e01a2067c12f28fd03362028a1880cb1e3403294b300ca0ed47cf87b30196006c99480cd2c4e55ac3ca40cd8c5a0302032c38900ca033409783b51fc25dec89483190026014c3e0913f04220912066c0650f6a1eb43c689fd291a2d7c09a92a5076a18b43f0933080cb1ed4065801b0f5a019466089fd0ede1e5464e96c720fa0a1ca758cf1070252345af40658712006c06580cd0f5a01943ca876f16aa27840678ba7075e1972067c22b06810196097801b1fc22dec0cd80c3100a0d7436b80dd219a4f34356841313ae55bc03290b4819b04bc3d68cc50ede1e549948ba2817f1ed40d74085810a35aa05ec085233502ce04287e680df02143ef4069a56e1e1c998940f08ba01a449f846d223e4e64a4f866b0eca1e6c05e89a705aa42bc7b287152cba01bc1ad406981660214034801b0cd61d943c3869506ce125424d86b1000246840338d5726620ba40ab82e105aa42bc8ca91ed210238dc0c8965d20a203dc2f685f305e23bb484291a31f4501a633587870d6e44247b28261092a19ac35b949f0eca355c9a4815700d20e5c2db40bd8236060a059d331003619acb6880131c6e0984152949f095a1d943c38d57256e3e5c0ab81e119fe01a44d385ef023e0934b1e84ff082a3e8c1e8835f1e5a59748f782b7036e3b3a04fd75d06c50246228822900060d3c3a387490d0e529c563404d90ca44940c685e1265500f600d8b8f03f21de200bd24d00070e9400180b3002e0fbca3780b30006006c1d2943d2fca098a00bc0b30006006c1d2915323a60ce44ca4003802e027c1d5801b074a00f413e827504de093c1b4804d0122000c534821920b6014c0ba810324a64ec4771832b2a3e0c0c128911301d64d4c0864003874a005c01e827d04de027c1b4804d01220db413a800327723d340ba80bd263e04649a940bd807a09f413a809f06da000c7a683a5002e09bc1b4804d01224ee4029824f0756006cb6680bd27ca46441288019125a03aa05ec3a5000600f413e93b90e22033413a809f06da3d340f88d95002e09bc1b4804d0122093c1d5801b2d9a02049f2889920ca094425a878523f2417477591b080070e9400b803d04fa09bc04f8369009a02441b6824f04f60eac00d83012762559477198951a4637bcc47810f253e547c12895950f0a47e41ae8a6300050246694887920120c048a3404d813e00f41b6826f04fa005c1d580bf074a013443c8f4502ea0fc41b2951f28f9013615b809f007a0db41b4827504fa02fc00d804d059a0b4c9dc905b1e9a3b140ba80cf1e4e0e1c8e38f94809b027c01e8369049e09f41d5801b074a0fc4059835d046a08bc0268a69043250ec0ba951f02ee4d4c128893522ed0136117823507e2027c01e824f07560e940268091277205d4a8f840726a60944a7e842d2419024602681f106ba027c01e824f0756006c1d293410396505c0ba82a927ca5654128404d845e08d41f8809f007a0db413a827d00363d3416b83231cfa013406b8da12681013604f803d049e0eac1d2827d06da547c1288f4106ba092c0339177092a3d5c35c90b71ec23d7c0ee852f0c960a0201ec04d05263f240268073074a) (q (ReplayFast.packedGroup 6 0x2140598d1704ee358a059c2831bb902160178d1b1ace09c46bc406f80c61a54018802f0eca1d3c3a687630d7638bc6fd8111283e01bc3988d1f1b0235c435282f9246501be3b18765146237ec3b4802f1ace250436a817d1b25018e018802f0eca1d8c3608d231b2a36d46c382770e6637ea018c02f0eca1e843b1876900c61b049f18d231b2a00c46bb82dd050637dc4a04031805e1d943d08769041a00c2031c0b300c605043b28769047e035a031c15b01661d943b486b11a4636d46e080630e5a091c00182831b2e35dc51a81cb07f2479c0378da31a6a36640428d46828302cc69180b3028236aa042c50903ca02120a0c15b01661a5401787a11b6a284401e84dd03960b946bb8de1008205046d79231241d056e059802f1b2902ce017879f0eca1e843b4815b1b22065c10681cb07f208fc6c7851d1a6202cc9824197832e00bc0ad8d1b0ec6359c1458dfa832f00bc0ad872f1b21056e34a819702b61ca43988db70d62369c25f803d09ba07140e5c06130550716148802f0d4a1d943d087630ed235c40208f6d1b5a378469982e5057e28b44a0415b832e0a440ad41979a3e1cc4017879f0eca1e843b48247050a345c106982b07f208fc030851d1a264c1468e80b3af16142406580b282fb1d943b187670d822c64578849b15f9056e3b18dfa82830a0cb9441139aee00bc6ca87650f421d8c3b482e51a6a25040b58501144d040e017827f04f2346a053c69d04a101be01787650f421da410683852f1600c6982823e805f029c018802f020605047d2811300dd05060898031005e1d3c3a681412aaa348c01290de8283040c0898031005e4f04037cdab1a463b4c929806e8207044c018803d005e1d943b181410d8a348c08198010106368c01284a71b5612c46dd4141806200bc3a7952321de1bda089c02f00620504877879f02b6044c8b3415b806201cc01e87650ece314a0a0c031007a05046d384d11b550506018803d097212fc6da411393a2145a088c7650ed2035e6bb80d703a9029e01887650ec628c440d86c480df00f43cf87650ece36d469184af1b4611dc1d98c3100aa056a018c1cb0061019e64a94cc808f1d943b187670ed2044cae9968f04523254661403180625fdc3b18329296500c608880310eca1d3c3a687630ed25a8c023806f047e0cac4a082731ade019cb2086bb02f901be023874f022200c43b2874d0f421d8c19286c11f2e1aec033843f2f161bf46f084d8808f044401884ad005e1e7c0a08197014e36fc0378661008d065e0ea8325056e36ac3a796a3005e1d343a99185151a065c34a86bb22a65e2c8e98d771b1a08140e281cd1b320bcc1e282a11a9e20d40f7938f111636fc4e58d46839b00bc3b18769083e07d40f88d971b7e351c2cd8264838b1d943b1876918462e0c1148ace832f0754192876304a209a431e8d870d3e37020bec76304a25fb4c094111838a032c0a040318f3e1984017879f0eca1d343b187690ea20444ab4832504e608fc4a080671aa25904bb18d632f0e079c6b880310c9e35d2033c7a100360ed40338323012a10920a0c01b076a365a088d569005e1d943b4832504e605ac3cf881b2f0e497c28b40778eca1d8c03b40b38eca1d8c52540a78e9e0dda037c74f0e9a1d4c3a884fb2685011e3b28763032d00be01787650ec6000c3b48a152fee4932017c047076a00bc02387650ec61d446cb80cb00ce0c949368a3080cf1d943b18769047e0442023c067005e1d3c3fa8047276255940379389312a0c0cb16406f8eca1da4023823f00de019c3b180a71aee1eb44a040a7805e1d943b195951461011e191831d0fea019c3b1804701c626eca594047808e1fd401787512a724612023c0a706461fd4033802f0eca1d8c5188141230a059c56a8db5165602cc24f80470f3e284a059c03d0e9e1d340594141807a00bc3a7874d094202ce35d92091421029e3d6806e813b1d943a787632b1628c2037c0670eca050403387650ec634445938d090db2365c3b180671a221d94684876917862c9c11486d90ece32bc0378323005e1d3c3a98751083e35dc17e9153276a58b46158cd3089e259ca9c803c80df019c3b1806f013a344459386d903a902763b287631a1101be3b2814080cf0ca43fa83210e9e00bca6480e70ea254e43c84047807a1d943b384cb1fa605fa017c02f0eca1d8c36081d11b2e358420f8d9903b61d8c0538251005e1d3c0ea82b7063a01bc071863d18ba39dc6e093e3059e07346c38d351aee019c34f804701da36ac21e809d0e0a1c2c688409d85f6038c2c887f70166140446d84ff0bae18dc3148dbe80df029c0ea831d056e07446cb8d61083e36640ed802f03961e7c3a787530f42461428f8c5d265e29049f182cf039a361c69a817d1aee019c17b804701da06ac0378d4f0faa06d404e41d58eca1d8c3b489b083a31d8c001802f1645029e01780a7276d07363b28769059a08fa053c765005e3e643a7802f2d461d343a886c3014e370439193370a7a16ba053c02f014e242c0328418814f1b0c3a796a318ba029c1668d770f661d8c3b494650452091a053c8e10d86029c3b18769039a519464c95f4839b1d943b48703014a512a053c769014d072e3a79274833f035c4a0402f8eca1da4192823f033e00bc3cf87630cc207144a08d631ae235cc5eb81e6838b) (ReplayFast.packedGroup 6 0x63c583405582a2547c02a806319ca209c66d406788a254945634063808e0154031951f19ba5234a8f8be5004e2d5c11583c3160e545442b88e5107e08ac0c74055aa3e011c02a8ce480c7009ca8f80471751018695b850f2cb9009ea8f80472a96009c18890cc804f011c013948d2c15009e0238a8100c233740138b570f5e339458382271e164ca440d8c6f1922094404d845116b50186023802700c2547cb044061808e0156a8f812f2a95011e3d6802680835fc4339895c8063001c1f4812f1eba245c902402f80e20d72009d48d2295001e00380610f3e004c0bd8661006200bc39c80410eca1d3c3b18767008e1b04ac68c8b2ba61b640334047806200bc39c80130f3e1e843b187671b8236546da8a6b0e5a04b42c88c8a808300f40098031005e1d943b18739008e01045188da3098236d2023c031005e1ce401e80130eca1d8ca9180751b5612d46da4013806200bc39c87631b761d9436080311b7a00bc6c98dbb0e52001c3a7874d0d6e004c6b98285048d00c60188079000e01843d0817b02f21e7c5358dbb1a8e602c6df4031800e018402387650ed208fc0bd802f02f2004c02a80310ec61d9c3a8873d2fee1b041fb937b124601ec031924300ee04ac69c806f023634f203cc00700c21e8402387650ed208fc029930b005e090c0bc80ff2f8a004c02a874d0ea642dc1d1807880f7011c00380532616083c7c7406380c2001c02387a10eca1da411f8053261605ec3cf802f04864bec0e7805500261d343a786bb09ae1d440bc892301fe1524573819912cd011e03180550062001c3b287630ece1da4023807b010a135c6bb8da30af215dc5cf408580c601ec096812300c2001c3cf81793042351203dcdbb008f00c4030802f0eca1e843b18769010a011c6b9807b12820e3c16e404780c604b42c8808502460184003879f0cc2011c0bc8d44810b018c02a8031000e135c042812d0b220274c1480a6813b00bc39e87630ece15e404e8cab1ace1cc46b840a7825a1644017873d00621d8c3b387691afa363c6ce82790e62574c8948944813b1d943b187670af219fc6514085805e1cf43b287631b2602146b9406380c2018c03740859b62367c398867f1a0901ee6c18dbb0e9e1d343b18da90d76029a037c06f000d018e02a803100c2001c017879f0eca1d343d087630ea205e40bd8d371a7a29ac1428b190cfe34fc26b86610b6a011a02ac007005e1e8403180551da60b92031d7fb000d01560038ed3000e01840bd8179007a00c43cf87a10ec61d9c0e9805500c601ec6a88d2b1ae606e48aa812c80f700c43b287630ed22502031c02f1a6e34f415f801080ab00f400387650e9a1d8c3b387690ea22d8c5a689f1089e350469f85bd00aa47842da8b52806300c40318079076a018203cc007010200bc3d08a5b073d018e3b2803d00c61eb437086db0d9e1c54683406380c600f46dd85c50259018e03080070f3e1d9c031803d02f6350433081b280c700c4003802f0f420204031893f073d018e03080850f3e1e84535403180c2018c018807880df05ec6a0403180de001c3cf87a10246074c76984ad00de048c0d880630ece00bc3b2803100f6364c6ae8db91b6203f40ee85251abe02d40fd88191156153c22895fa80df0184042806f00c61d9c3b4803100f201ec6d88d5f016a078c095945880f71d9c2bc80b480f302143b380070e9a1d446a081790b665bca018c76700f236cc05a807b006234fa042c17b000d01ee3b380b50b7e001c017874d0ea2135c39e85af249501e601787651b2636c46af873d1b761cc4065841919d901be031876700c20e94003879f0eca1d343b48751007a06cc6dc8db100de357c6cf80b503c601541d9847d23c2605401b85af1a8209ac095811e80df1d9c0d987650ed236c46af84c3016a113c0e140638f3e196a030c02f1919010600387650ece27b2003c007005e1cf201dc7ad073500c62df812c800f00c401787650ec6018c34a8007007637ec0208d1b1b1235e43528f3123021f1c03d941f1b2901063b1803b1bf6001c0318695006200bc3b287a10ed202cc11f9305040a010435280611b0247d48c087c700f6507c6da4061805e1a9451a87631bf61cc43b4802f0f421d9411f9305040a1a5403d87c7230247d46c340418ec600ec06b8dfa807700c4020803b052209dc6c34041805e00c46bc81031b29001e01787650ed2010411f820f23de0adc9858061000e364468d8d3100f2363a003c0070082083c98580610eca1da411f82b723de00c403782771b0234b46be80798a12131447c406f800e00c401dcd190206348a003c769008247bc107930b00c200ec3b2823f056e00c401787631bf6001c1a280d70f3e14743b2876700de36046ce82eb15a612b403c406f8e62368c10587c90faa4b8c69a4007805e364468d8d311b1e001c105404180c61a54018802f0eca1d3c3a687a10ec61d9c0428dfb0166364468d8d671af2010410386bb00de365415b82e514620274a0f84b7045a12543e386d50cfe46041fb8b011b1e095402d80c908fe364c28085bb101502ce3b18031010a37ec05980d79a3e1cc469140b38ec600c40428dfb016636043988d868167018c3b18031010a37ec05980410d2a1d94919882123021f543e38fed095a507c5088db50226082c4e88da2816735c43988d76810b)))) (q (q (ReplayFast.packedGroup 6 0xd72023c00d029e02b4050804707ea1eb45f98d03049e0eec18440478142280c05096911e160c647cc803189aa00c201fc609025900ae0508f98801b0284006881b1f3100363398d57001a033c3c380cd005600fc4b99359012d00fe00680cf02be355c066803f10361d7c023911f093e5f4a023c03d019602b48da80fc80570034067815f0c12355c3399331256e055c923840903a21964152400d90361e34a59800d029e00f437380c9007e206c05680fc801b00ac075815f0ce628640f0949f263201dc0a783f1039e1054166800d09ae1ae432f84270e3e0204477402b8ce600fc98c949f03c228640af802b1ec6011a015c1571aae43b401591ed082a17fc09640ebae2201dc6ab869501421ecc3d680ea82bf206c6ea403f86ba07844128d5702be08cc01f413d88d21a3402e813d079106763da815c8337132c01e41938f1a0284952414f8f6a053a0c8c0cb256e05b423394d8829f02844b5814f2bc105b6988801282bf08ec41240ad8f6a000c056896b0006053e0978df6815b05b400180a102be2c2a050c14f03f6037420c80cb00ca242c470819d015a0c6411086830e8e44ec0fd80a10d360642056c1fb0326067405085630aca1d6c18a80ac832710640fd80dd033a07ec0cd80cb00ca242c47082210d1211244bf86830e8e064a08dc11b03a107ee20c820b03f6019448588e101960674050878d041a29d41108319010a52ca106c1fb033a1aba105c6d103f75234050419d8142523405081e91ba904d6a488026814b2cec0b4853281431eb420c8065121644ec00d867d0142067459c8135014a4724597413583f6028420c806512162384065867d2eaa201411086ad0e2a4c9c5b440a1883219f409a80a1040f5d5440293cd0482505410983ef1e16073c20a40a1826a1064065801b00ca242c64c81fb1076238433e823f014a2dec05093270d122ef4224851d2b023daa0fdc1fb21f908162fa802683f71064065801b00ca242c64c8135115e23843c687ad0f665194baa80c30442048c7858c8301ba019c65641f5a826009a045c0272c9a18645a8406f811601ba075c0eb1746341cadd8d0281d719b40ab81f5025e33ac0758c9c83eb34346568713191d07960f2868e83d7081410681f5184634245478207194604ac1058027031a15740fd81eb0f4e41ba106c1f5140e2edc1ae83ef163208341dd862d17e20824108c49b07760fbc36b9533016108365db820d17e2030c09183af0416567466180271632000c0fa8c2301ba381c6518a8f23ba06347d0911d0c7258044658fe1127622c463c8e89245614247ce420d841656740138bb703ea308c684840101ba328c893830f151d082e7b192a484130d9c001837904a107e6937865e83eb0f9c68481f916c62ca45f892a50f5e3d8c68280ab0342182c63c8a8f163222ec5db89192a5a07d442b83d9084d081e99492a4840b44a4a72414d8bd605320ffc60b015507ee0018b1883f3281c68487af1a0a05344d185ea83eb102c5f883491a121ddc1fd83e716c64a940d08b1912ea31e4a96885710a220fc42e800f04a244a4547809b05920a747b541eb825661020f4c6090201079653b896c83b708ac1a941d59c120ae471341d389de136c01e4007800e0dca014c00700510656003819483a3001c55741cf800e3d720e6c0072bd9072e00395d88393001c47a41c5800e106a0e1c00724d506ce00393ae8363001c84741a1800e43220ccc0072f51065e003955082fb001c8d8416b800e5ada0adc0071c490546003963c829b001c99f4141800e4b02096c0071d0d047e0038f808237001c9cd4113800e43c2055c0070f49025e0038760812b547c9948095012e0ba420c92a4812f550c1c181492b7a048c9949381004e4a9c05581e3149a2e0c5d282e323b6233c40781bd012e5262055c2e9270211941c180ab12ca1394aa181490c1a161c2ac8123004e25d408985db119621541a98e670609044e9949381254e226a088ca510efa29ea081cbc3066230aa080c00721fd02ae1f8925a812b001c232860d254e556c1c181390b0e051c3ab875b0ebe49d418394990a2e025437982ab042a207caa3957b0e76467c5a34095a9321194aad8095103e138a04ac007070604e40a384650c1a145c27994990b0e1d6c93a87570ebe0c1c95380ab020255ec0bd8175012a0e72080c00705b62aa207fc7ad020103f600385310165011e336804681af454c355978b04c608f406983f127bd0326009969e81671e3414d96d8813b1e34a9381c929d501863018026802752343c8800700f64adc009866d007a02741ae942d0e7a02a403082ec802701ec059835d2662004c95b807a816701eca46835d2662001c33692b72cba31940ab81f723da2524300908f0e79029ea418924813b0d740b6407b80f63f8419f407b80f60d740b5407b88321e34952807b010b001ca05407b800e0fc403d8419007a1a6c3d28609014208843d68bf31522329463d83a90b96537a03dc35d083253c203cc2d118b901de4908986804f547c01340758d9600f2023c41503420abc9de4027808e552c0038531004d01be336814c80c7113c01e4027aa3e011c01340559aae511c33685610c1a16348f14027804e582c1c48054804f05446728b57004e2ea402a801b16523074aa5812f19ba08ac8e4885711ca20fc0978cdd16ae) (q (ReplayFast.packedGroup 6 0x7520adc23b02b5096ea35811d044a004a125c24b170108a60f5822914de067a102c1db12f21dc203ac075054e091a0d2d893019a185c0674027851e018497c8027040a00ccbcd41578cda355c34781570d1a0b0422e90ed051a096c0d2827ba1b6125c13d428d9aae19b40ab868d08ba43b4347948d2cba47b414690db02150b061ae948d0cda1a340ab868f2cba08f41479583050e04b215fc12f03d64ca40e7405583d60154b45819f031d0af6256855682db12b40b6403d890a00f215dc54300790ae625a803c855f12cc01e42ab897a00f2154c4c900790a9e369803c854b1b7c01e42a3898e00f2150c4cf00790a6e269803c8533121c01e42978b8e00f214ac5d70c250a4e2eb86428523175c31f41ab8bae06aa013c5fb004d0a3e27c8026851b13ec013428b8c56009a0d2c1a5004d0a263028026850f180401342858bfe009a141c569004d0296052835c82bb006c0ae428180360f8a13fc003069d09f600183e084f70f9c1ef40458036011213cc0030ddd09de00189be84eb000c14a427380060a5a03bc0772c2d09c6001955684df000cb354171856e05c20cad435032909b61ae828c84875464121894c84d703240a58401014109a6226803c84cb0f5401e4263877a00f2130d3db26e102b6198832f0159097e7b5822c84bb536cb698687116e1d1ca7442578a8e00f212ac12701d6027404880c884a31ec4006424d8f62032a006c00d14350826006820883d700340f54111801a0442081c00d0205092e00692368233003408c4109801a0422122c00d2ce902260068088802f003400b418f801a063a121c00d058909060068eee828700340a1423b801a0f3a062c00d018908e60068402820f003408341e7801a079a0b8c00d02e101160068044846b00344f84231801a2512116c00d04a1086e006859e843300346344217801a2a9210ac00d0dfd083600687be841700345c341fb801a2f520f0c00d2c1d077e006961e83a30034a4041cf801a262a0e1c00d13ed06c60068fa6833b0034469419b801a260a0c9c00d13a906460068a2a83070034512416d801a174a0b0c00d17bd057e0068c8082b7003451e414f801a29920a6c00d1705052e0068bda826300345884127801a2c9a08ec00d169903fe0068b6a81fb00345b740f5801a3442075c00d190903a60068c2a819f003466740cd801a33f2065c00d17f903260068cae818f003460640bf801a2cda059c00d184d02b60068bc88143003460b409d801a2f0a04bc00d166502360068bf88117003452b407d801a2b3a03dc00d153501960068ae880ab00345964053801a2b12023c00d14f500ae0068a5080272bdc006c01300565234b59800c8027004c015c00d014244a45014013801a5ac40e38dd4801f5e2c133830b2fb100360068013001e015403e80ad00560c641108053008e0324032890b22764724009800f046216e46ab8161017d011e0a78053007a1b9c0078047015a02cc056803d025e0272029c013291a003c6ab807d00260034056878d1baa049c04687b30f5a52dc6148a9900770fc40e78131004d00ae007866d1d16053c01e86e7001e011c05682ef005604bc07e402b801e0bbc0a7803d0dce011c04b400f801e01f4009800d015a02843d68a0315223fcc34d8ca51746388a007c05300260284056803b00fa011c1f88e4d005605341a6814b10a221740068bef029e1eb46819335001d00ee05080470026014c03d816f0075014e0298013011e011c95e40538026014c05081e91405014e009808f07e2011c18c808b1da6494c02991f2811711dc0cd407d808e29c40094055a91a0232009c0a1008e015400994f080ab011c3d9801301d228e200cc12f2a4d004e0238013047e0c647f0819300271ecc0a78055044a01f4009801901160ba4064408b815a0194485913b239258d200cc013266201f40a78055044a1ecc02380ad1cda006442d8855122201942a2808b0f5a541c54c8cad2996320a045c66d0f6600343c68849004e1eb4a5b8c291f86031a00cd1c914aa0d4a009c0ad00aa053c112801302da0194485913b025e011c03e819c802704bc03e814f00aa089402380ad00320ba4009818300c9006618c807d029e01541128047015a006404580cb00c9022e6ab81df2cf619b4006931f0f1a004c3c5868d03ee269c08985e903621cf200cc047063239b46ab807d03be59ec27d814f00aa19b40458013003207dc08e91570e324b0c0bf408b815a01940ad80f5121501f66ab8047165201f40b690db04e6597489781f680fb003459483e7029e015411287b3015a1eb45fd944f1a1a5414197824f10ae214c8b8882d00f9015687e80550632088433680ad0f1a04bc045868d08921eb4c1a8a4717ce2d3a065c90b227603fa045c12f00aa0c641108047015a0ba406480651652060a02ac0ad21fa04bc0b680651652242c94a913b1192032c998860d08de0154b3d9115295e022c27285db004d032e87e8047262200f40978191012f02b404e4047819a003402380cb0cda1e6404b831904662ca41f783af1fba104421240cd8056032e02383c707de032c04b8319008e0d740c98d5704663dec01ac03504b64f32065c0970632011c09793cd07de073c26a84150eb61d5440281c2812f3c2c04b406b80d62be204bc35d01421e3498892a4808f011c4128d57058e) (ReplayFast.packedGroup 6 0x1e3c4808f0ac20cd49ad8007013d022e22881ea80f3022c09580a080df049403c97f500de00260928119225207ac07180af00122ca483880c701b60694126832f02521394be3822d062e19d2094d2cd119619d442a8270823344a40f580af069200245948b81023241c405a855b0252047e40d822c823344a4a5a41059b42066a057d1292b66549a007d78b0f0a19cc02086fd0e421c7c815811e801344a4594800f29661e1433981051ed65f1c38a80c72f1600247aa80af297d003e89491332b662ca40f5822d018e036c2ae8129001e04643d8813781960c5c093400f83d644a4116913300f2036c063855d0252003c0cf823f1f6a19547f34129826227244ef81e2824b44a4a5941218ac24c0ca24411780720acc7fd86fd020314e47aa40e382d601e4c1940db82d65172063c3ed051202aa03cc0852d7900de73680c6804b01cc99880730cda5ac400580250e3a119c01f807921c2034cb37402580e619b473b8d570016448405582851eaa00dc01282ad2299031e0868010815f038c06a80db1359002e039800b07e2021409280af1cea14fc32f40af82024adc0a9934880e701cc0f486c1045a07ac3328021015e0d240ef932711d2216c0638003022d02be0398f0b28f101ce10d81eb00e62c8c11680af01ba000c0108e6314dd02be0f586c100e602bc088c285020102be11686650042580ca5b4073964607ac11680af00e6089c07f870301f902be00181110d8207ac11680af024201241f783bb0411048633280ff011a268498a40af8dae0ebc843928d0cbd01ce11686c103d64c9c4748843105e237c42e811107de0084380812101ea04a4057808d0d3e082413c827d04ea02cc039831107b637941ac8fea82535d5440286ac8243000c0f5870301fa03ac189827501be093c03d80cb01ba5d5406183af04164bd48394111804207ac11686650d82067c99388e910b6031c001811128ee045e3328e650221031e0cf81eb22b25a2c0638351065e0a02088c0ff018e5192057c0ff011a2db4123409d81ea03f41c68fe1013a049c05780ea821b020409f40e786a62164040890481a3025c04d923e818f08ac4bd81da810357d404d821a80ff02fc04d80c680931ebc06540479bbe0abc795402d813a04ac03d40218cc244a49948123025207c4a8f8111028600840c980d1008e05fc040865f005a0f9c0648fe10242517c3e280e70a7e043421383110092523403f410d883e1ce403fc7af046100b632f8123008e05fc7f0912925f6048499481f12a3e0444010945f28d6004c00180a10cc20a147d4818d04d624ac8df841f044200b412d40478cbe4ca4a8f802100fe1984894812901a2044408b812102f2048c0f8951f26520084a2f825b008e05340868420822f045c9c797cf2f560752090c0d11fc24ca4a8f80210026000c894945f024606040c392fb13fe045c76b41119fc24ca4a8f80210026000c894945f02460ed45948181030e4bdc97d86c881a34ca4a8f802101a244a4a2f812303e23f84088825b027602e421081ad296d044601093292a3e01fea4694b6809351ac009811d04b65a9ca964021aa3e44a4994828b051a056c11a80211652050c03f9503044a54b442b883f0222103c090813b00923692088d1290516547c994828d00422ca403f9503046a056c0a1952d0cc20a142ae8851224a0cbc497865f0c2a4b34272813701ce18c429f811122c61bda09bd1290252547c145807f008e3a6409f407f8252547c1468021051604ac0cd865f00fe07cc0a7866102da0204073407f82520a2c146951f004204ac32f819b008e0f9c091817f010201fc330816d01ce07bc93181e5033e1082073c13701cd05b6a8f853f2bde51ea09bc3e7081a562409b414f851a04a4a8f828b265244a4010804716520f9c0ad812303e619840a68173271e00cc98f8cd51c8505360f981230c8a16442d481632f9e3a4c6e286b51d1e05b4461904e808f3f848948123103e02e4330897102fe197c06880d5050a074c2d4829280434ca4894951f051a056c0018fe10516048c023814f076a053440f9201017625c40bf865f2242109c01081d30b525b320a6d12902520a2c146951f265208d4023812b1fc2056c001814f076a050c0d5814d02e2048c12f826f02fd06ae09d81ab050a1982137c1231d2615e4746866109ae0a14747865f0d6a063430a8e791cfe449c1fe845484bf44a4994828d2a3e0a2c7f0815b0006011c0a781232a3e4ca489492f702f20ed40a1812b029a0274200892b083e3e2c6e6414fa252048c0c0820325ee27fa023d3292252547c146815b00063f8414582352a06053c045822504de2144892825f01820ed4023813f0406156c097865f0cc208fc30a9003050a3abc28285da84bf44a4a8f828b26520a340ad814300f608d4a81808b04de2144432885d2c8609e409f829d04bd0a3609181f08517547c091828b14de07c60618b0d219a1b5c1dd934103e20602145c12b2a3e523499491292f260742094d3292a3e0a2c146812b025252da146c35d2a3e04a4a3c428ba252547c094813e84771ebc06441d58516196a094d32922520d74a8f815b00061914392812f291a07ac0cf8235047e0a947f084770362402c344900111ce23a41da889f1086216c0a195152a0651ac0449519025214341658eb305920aecc068ed3053a))) (q (q (ReplayFast.packedGroup 6 0x62c5d783ff06e9018e228835129b6216445a806680af015c003802b053e0f9c1a4945d00c6557c0f5819f00aa01aa031c057000e0a54031406b80a6215c42c88e5116a019c6cd4063800e517402b802b053e003407b832f29aa19d46cd812b04fe055c0f540578056001c14f800d07ce03dc055806100ae011402594d7002f0a5c00b8f3a80970d24003931103d6067ca2e80a104ba08b422495da808b0d24129945b016a0114098855d129a3cecae7822510ae2394416883f00964c4402fc18f03d5015e1a4805584a200b2025c44900c6173414b824505460aa40f5822504e628640f3400d800e0034a5b94b3005e15741f3829f011a00ac0d0821b065e51a4a5b81d10692031412395cf04fe11240f580378d263eac01b400d965200ac1f3800d0f5e03f402580031be9012e39287af019604fc4a68857107e1c94a5981a1043601446fa400d8056001c01087b7001900b601680c88057012c01580552b760d7202ac02b00960d7424d94b307ae00bc010813f066e072c3c283e9020a001c0d086731652015c04081c900225eac0db954d036612a426d402b809600aca59835d136a0092015c04b07d202ac116810506ba0154015870100be07e439c405f83d619d4c1994d501824c54474884300be366c0358739083e0c44ad1405fa9de037a02ac00702ae04bc9888294805707ac0388739000e012c1168b2903d601d40828311005607e433a402b845a07ac3328b29009e1b1c02a88df11d223ac42186a316c2017c04b802b020e2fa406882ca80e3012c1168337020a1c5c0388311065242d413d810b0de20a74ad786753066030498a95c1058501d6009814b023a598c5b0407180960fa448a405f845a19d40f38b61049901563418055007e030202ac8230d062d1411380648097001ca3583e728f2549c0978021034200bc15f96d31166239441f805480732ca4add8790805f0a140ea40078f2e00bc0388039000e087a01cc79700965234a59804b007200bc03887970ac2247c1ae948d00e61e140ca404b805e00e406e823e8073023c3cb80dd005e07ac994804b0f2e0374017948d00724ca40f58071000e01d41d2805d00be183403bc1410e7901d6803932900061e5c33a405f8f2e366a02ec257139209a412b81e307ca094a02dd8331b36012ca6a8269141d00e63cb802f03d600e4306910722164d5c224812326520854a93804b0f6204b4344810329b9012ea9394b3045600f6a469832807301c41ae879700724ca46cd4039a16644cc01c90170f2e00bc0f5807104d2425c21a90a30556393c97d803d07e26004172403da26642cc03890a30556393c97d8edd0f2e00bc0f5808904564ca4c194039807200bc0388120807300bc03892e10f2e07ac01c909704d2366a01cd133005e01c497087970b0a11ec79b805b1dba53540dc8fd6805f1e5c017807f005e4d6c017935700e2247cb6f8475050e00e434580a902fe01c4017891f2dbe11d49ab8287260200e434587a3003a058c0b3803d1eaa355c08b833d2cf500f6b6f868b08ea0354879820f056100e698c868f118e19c4484838b294243cc0b38290805f00bc04f879702725f242318039007a3b8416a403d8ac201c404f802f00ba5f2401c868b029246748f6803d2322034c08a8c5c807b00bc0a485610f2e01c4899849d00724674a838115045a01d40868dd31dbe0a8476e40398e7a1e5c038849d025e027cbe49133029200bc096867500061a2c054805d000e035c23180c7028208b44638263009500be02f803900e252342b080f326325bac3ac809f2f92001c09680a723aa00bc87d922d26f20394bf6821d2acd00be3cb807100be00e4a469313025e027cbe491330cea25c498c8147045a001c2c8807702f605040e297ed10e62774705802f05720aac01e80ed1bda386c05e8e3880ef04b40c2980101b2020a02fc797013e017a01cc0db021e027c00381472f92118c6ab803900ee2b4206dc147000e05dc08781c0813f001c3d18585013e036c34881330eba19c4071817723a9038eb55889481b7027c08785850f46001c02e868d0eba1a5c4b640c7800e15843c2956102a2044c1ab8346813f01c41c585850d1900ce0198343221a083ca9a97aa80e305bc04f807126ba5c6c0788cd0813f023c2b0809f12463fe40f980c7123e4d5c143871b0521031e04f8561124605d4aca40c18cea089cc19409f81ba1e5c04f8003015f4ca433a409f8f2e08b4003816f03d6055404f83e7100e028609b87b10cea0c5c4e4409f833e07ac0aa8137015a1ec41a5885711ca03849948130811f4ca420b405386a60d44001832f00a501fe48f94b2805f00bc6e782a11db100be15c82ab1ba1001ebe697d50a760ed4003802f018201fcbe487a3050e2c5c148407f800e11d4003802f0f12023c2b08e19022608f2003c07f0292001a03fce05011e08fc03f809f0c1e1e242b0829f1f524bdc2d9407f813e1834047860f00fe25c4bf3935a80ff027c307860729aa027c30380a103d601fc11595268143023cc19407f813e183404782870f460284a70801b00fe219a050c01b031a0ed47bf409fa26e027c06094b2813f028414f9357011e5f24bea844905ce3f8410a9527013e60ca050c1eb26ae048c047801b2f921124603822d2652549c1029832813f07ac00d822b0f6203a46698bdd0d89) (ReplayFast.packedGroup 6 0x1c94a5b83f100021c94a5981a100021c94a5980090f5e0d24016813f04aa00ec0f5400987e6000439281ff296500060118009000201bc00c83b5015a003ca4698330cea0894138885711ca20fc0e3805e8003002400c8001001e52340088123076a39b4011983328ba005c33a97e71b36004c1128e971d6e024432a81eb2d964c6413381e71d51008e00080092a4d00460008009307200440118017801e006400b806100ed005e00780010012549ca2e948d00320e9407b8045002e1ec4b95804b019d008e1da80188023009c0148001001e52340048019074a549c009802300220f9cb7092012a0e109c1fd840b047203dc18f824903fa19d2013c0010012009c007948d001a008e004800f291a60cca2e8d9b002600444b89201017602e4a83802301a60ad478f9497011500a60048001004f549c0048042802760cca6a809b1b350026007812f005e002401383e703420004014801325ba55bc2714013805e0f9c00781a1025e0024000948d047e067c0f580210062004c032821708a200444b88f0e8063003ca468001025e067c010802f00120f9c0d08031002200d40444031801e04bc000948d003208fc0108029005e0f9c0d08009240202ec21381fd0046462a014c00f004200040978019005e0f9c0d08009291a067c014817b0022022401a8216805f44a4007812f000200640138fe1005e4b74ab7817b09c500be0078001291a04bc0cf823f004e3f8401086451e2a3c5c32f86611dee0a147d480fb1dca075c100881911560af43f1921d09ce3c4454a8f12804f003c00c80270c1201da013c00f025e0004a468019047e067c0f58021074a06c423b8f0f2fce05ec7598e0920160904044821705360bd200cc001001e5234020823f004e003ca46800100824c7c00c803107ce04bc59480f7012608b438a97f106de1e42013c0410002003ca46804d1cda04bc00c8221008e2144c19945d1e4a5354b3d8027035e00bc1478fab0d52366a013c00f025e0004a46804d0032010411080470cea39b4a2e8f25000601643368961045a06a4a6a8851229a007c02b87b1019e03a40658789005e05a489f83991c8a06640cb802719fe59b494e803e809b0104000800f291a071c11f4019801e000400c800f00022184020c0010082549c0208031001e5234026822530650136026804f07e61844055404f801e0134020803100060004a46945d29aa3c9478688771d5e013c7dd81b51efe0efca0881ed200a3ffc32887a70199013e006812d00c2069451f9004809b010401880030002003ca46804d306651746cd94d51e4a026c555404d801e52340e3800f0082366ca2e806f07e600c4001948d03d60244228812308561094800832913320982021c00100a9010601880030002003c097822900423c340f5804122524b747f081cf2ade4002020c001001e04bc1148035825e07ac001802106a6215c47280e1023d00c6000968b001e52340098675025e00840f5819f0cc23f84142806b00c9000600783bb0062000433a835d291a5d548468995274207ac1968041047200d449a8b78806b0fbc11682090d8e052c0b08097041a21ba000c0310cea003c1dd803127da0fbc01a914f0006000402183ef006a453c1ae8499291a27e44498f6a806b0fbc1ae948d018620147a180351c0e362cb348e552f0a50541098e9902ca0ac2021c1e704120932020d48d001a0d7400a804101de01b4524404186ba523400683ef086624940208b1d16f2124c0ac4041a91a0034219892506ba00541f793cd00821d7c3ac835502fa138a020c35d07de52349a981450866010421295330906126c116804f291a08840f586ad0e02076433a404187de5234219800d016100c600783bb0082523401890f480830fbc560800f291a04bc103400f801e52ca017c55d0099003e7f094b3001e00bc02081a32966003c017804107de287c006842915810106bf1800a805f003ca598021296e5194017800b018a00de088855d26322864110844913b100be01787470e8a03fca32800f29660084a5b8b2304e2216445a857f089244a401b402f81fe51940439465296600840178331065e02cc04695850036538ca34818901cd00be0af94b701fe519400794b3004203d41a8885110b2203402080a3001a00bc0598fd12d6204fa020c55b0eea1ef2007d4b3004252dc0af81eb0386003c020946503c2018ca6d93768083003ca59807306ba010409a838c808307ac007815f296e52cc010807306ba019c56388b7101e0e3407f8021001a44a40598fd128d1003ea59807302be00840f594b716460244a32835d01ea0214a348067158e22b4892811100e2028c24d8785143e010c020800f0e421c7c77a40718c3e52ec2ee84e50ce6063412c80b280cf156c2ae81350145010e40283350236010c0e640278cda009a02bc3cb2e5a02fc112807c808f011c00d800302b6014a023d1c900f20d4a013c283004d00fe0238f2880735234015c00b296500360378057007e003402b812f03d60a7c0158349000e0f9c010802f00ce48fc3e282430aba21446bf80390459019e010812f03d6001c033811d01224562033c02103d6001c1158067065e052c035c45104b9019e0f5822b00421914003859100c60d44a2f80c90296086442b885110b21ddc41f885d101a53b406f81bf037a0c440eb80f9033a)) (q (ReplayFast.packedGroup 5 0x44a46823f033e0054006800120fa366c00881eb0012523433a82a5033e000c01e82690d1223a4a93801300b6216cae182572a1e0572001c009291a00440f580150cea000c152800b1b35005683e800080230014000948d2e22001c1368790801f0004003824a8017017402d400580720024005800f025e000400c801f002a04f433a8003000e0044132817b0009006600580012626003c005800119a2007400380f3094e0054097822d2fce092c14c8009306619d4a93822500263ad200bc001000e06942ed88cb10aa02b41388674802b002400b801f0029005e998800a802b003c005800100124adc234801d08ea3b6cb6f812f000e4c7c8c991ed002a5974b98871703ee040416f81f503da069a00ac3e7025a00cc1434011845a000409793d9054e19d2007d6cf0001002e00580732965002e0f5800b000208b436380ae8017002c0048001291a067c11681eb0cca1a0c474885b02aa014c01080a080170024a46801b001e0ed4005400f8012523411f819f000241f4006c001012a006ca4683b52652080c0098eae80171b14084400981ba0006000800b001200640c88127001a1b640f5800f06ba005407781a2801b002400c80110196049c00583ef06ba0eec1048017001a084200bc0090016000439280b6802300241d7975506ba002c00087250022559400b806904662ca431e969b2e61005e00580010e4a0044ab280090186048cbaa8221003203241ae81eb29663c2c0128029078203aa008c009075e006409380030002002c07e831320b1002600494770001002e00087251646005c0048a6f0002002cbaa80c3100a088411b822f024607ac36c80110032064407583c10ab60294067400b8022000400b8725043600040048a6f004608dc0f586d904421c94a59800914de0d7400087250042002c1e087af0051008e000804900021ebc0008023002e1c94a5980c901d6002453797e303d6082c0c180010db20d7415b8021010a1a04013807b10be00a41e08ac728c2088c45688b70e8e4494432880f2bfe03a408882770376063499285dd037a0f3427381dd013239c2014c55d0ab604d406740278e7e1d04a30402380021c9401540198f5e000200bc0010e4a2d1a004c009001f2ae40004009801e00043d7872503f60f9c00481a101d5002600087250f5e005c00781fb001a002409f801900360274065401980021c943d780172bea002409f8021024e0894ae28050802f00043d7802106921c9400581e904aa52dc6fa81eb000600da007c00f000637d4000400f80021ebc0048725001e0044a59813f2bea5bec42b883f1fc2086c0288126802308ec000400f8002) (ReplayFast.packedGroup 2 0x2a3e000499494b3000a0004003948d00060254aa1864d007a001400080030012550cbe384e5051e003c2af80172a4d000e00080050006002c1f38af28017000ca468009002200540f5803d000a549c056867504e2215c7b5883f053a004ca1f40038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42685 : (runProg 6 (evenMask 217) (s42685,get4 s42685 0) p42685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h96 h104 h108 h116 h117 h118 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,Z7523,(R u1 Z3 1)⟩,⟨(R (R Z783 u12 12) u32 32),Z4684,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1566,Z5523,Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z6793,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u76 Z185 76),Z3635,(R (R Z7761 u104 104) u116 116),(R u76 Z185 76)⟩,⟨Z981,Z5034,Z981,Z981⟩,⟨Z1764,Z5750,Z1764,Z1764⟩,⟨(R (R Z2581 u54 54) u58 58),Z6918,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5163 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2825,(R Z7074 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4307,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1372,Z5337,Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6430 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7311,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7576 u116 116),(R u65 Z21 65)⟩,⟨Z864,(R Z4727 u127 127),Z864,Z864⟩,⟨(R u96 Z1643 96),(R Z5571 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2422,(R Z6816 u116 116),Z2422,Z2422⟩⟩,⟨⟨Z270,Z3689,(R Z7824 u104 104),Z270⟩,⟨(R Z1046 u53 53),(R Z5067 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨Z2634,(R Z6938 u80 80),Z2634,Z2634⟩⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,⟨(R u96 Z1217 96),(R (R Z5186 u84 84) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u7 Z1981 7),(R Z6014 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2864 117),(R Z7114 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z637,Z4380,Z637,Z637⟩,⟨Z1392,(R Z5381 u127 127),Z1392,Z1392⟩,⟨Z2226,Z6618,Z2226,Z2226⟩,⟨(R u126 Z3206 126),Z7359,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z7603 u116 116),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),Z4921,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1701 65),Z5672,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u127 127),(R Z6859 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3727,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R Z5096 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1829,(R Z5801 u127 127),Z1829,Z1829⟩,⟨Z2667,(R Z6978 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z478 76),(R Z4136 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2024 u104 104),(R Z6154 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2940 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z683,(R Z4512 u127 127),Z683,Z683⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5416 u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2247,(R Z6710 u116 116),Z2247,Z2247⟩,⟨Z3326,(R Z7408 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7725 u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z961,Z5000,Z961,Z961⟩,⟨Z1744,(R Z5701 u127 127),Z1744,Z1744⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z6889,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u118 118),(R (R Z5137 u84 84) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5830,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2683,(R Z7051 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z522 76),(R Z4184 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1338,Z5300,Z1338,Z1338⟩,⟨(R u121 Z2112 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7290 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4620 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),(R Z5480 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6741,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z7537 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4691 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1578 u32 32),Z5532,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2388 126),Z6798,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,(R Z7780 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z985,Z5039,Z985,Z985⟩,⟨Z1787,Z5755,Z1787,Z1787⟩,⟨(R (R Z2586 u54 54) u58 58),Z6922,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,(R Z5862 u127 127),Z1937,Z1937⟩,⟨Z2834,Z7082,Z2834,Z2834⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨Z1377,Z5353,Z1377,Z1377⟩,⟨(R Z2185 u108 108),Z6450,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3060 121),Z7322,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,Z7585,(R u65 Z26 65)⟩,⟨Z879,(R Z4731 u127 127),Z879,Z879⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5585 u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2427,Z6829,Z2427,Z2427⟩⟩,⟨⟨Z288,Z3694,(R Z7830 u116 116),Z288⟩,⟨Z1054,(R Z5076 u84 84),Z1054,Z1054⟩,⟨Z1816,(R Z5782 u127 127),Z1816,Z1816⟩,⟨Z2652,Z6946,Z2652,Z2652⟩⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,⟨(R u96 Z1228 96),Z5193,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u7 Z1990 7),(R Z6042 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7129,Z2885,Z2885⟩⟩,⟨⟨Z647,Z4414,Z647,Z647⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨Z2233,(R Z6638 u108 108),Z2233,Z2233⟩,⟨Z3231,Z7380,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R (R Z7628 u108 108) u116 116),(R u1 Z42 1)⟩,⟨Z917,Z4945,Z917,Z917⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R u64 Z2460 64),(R Z6867 u116 116),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3735,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5106 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1833,(R Z5810 u127 127),Z1833,Z1833⟩,⟨Z2671,Z6993,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z482 76),(R Z4152 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,Z5270,Z1288,Z1288⟩,⟨Z2042,(R Z6234 u80 80),Z2042,Z2042⟩,⟨(R u57 Z2947 57),(R Z7225 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z696,Z4564,Z696,Z696⟩,⟨(R (R Z1470 u30 30) u61 61),Z5429,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,Z6718,Z2254,Z2254⟩,⟨Z3352,(R (R Z7421 u80 80) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R Z7737 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),Z5012,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1752,Z5715,Z1752,Z1752⟩,⟨(R u57 Z2522 57),Z6893,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z334,Z3783,Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1893,(R Z5837 u127 127),Z1893,Z1893⟩,⟨Z2687,Z7056,Z2687,Z2687⟩⟩,⟨⟨(R u76 Z529 76),Z4200,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1346,(R Z5306 u127 127),Z1346,Z1346⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4644,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),Z5491,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2326,Z6752,Z2326,Z2326⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R Z7555 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1584 96),Z5542,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2394 126),Z6806,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3651,(R Z7799 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,(R Z5046 u127 127),Z989,Z989⟩,⟨Z1792,Z5766,Z1792,Z1792⟩,⟨(R Z2611 u118 118),(R Z6927 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5176 u84 84),Z1182,Z1182⟩,⟨Z1957,(R Z5872 u127 127),Z1957,Z1957⟩,⟨Z2850,Z7088,Z2850,Z2850⟩⟩,⟨⟨Z620,Z4336,Z620,Z620⟩,⟨Z1384,(R Z5362 u127 127),Z1384,Z1384⟩,⟨Z2189,(R Z6514 u104 104),Z2189,Z2189⟩,⟨(R u64 Z3089 64),Z7333,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7590,(R u65 Z30 65)⟩,⟨Z897,(R Z4909 u84 84),Z897,Z897⟩,⟨(R u1 Z1666 1),Z5660,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6839,Z2432,Z2432⟩⟩,⟨⟨Z293,Z3710,(R (R Z7843 u104 104) u108 108),Z293⟩,⟨(R u117 Z1064 117),(R Z5082 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1820,Z5790,Z1820,Z1820⟩,⟨Z2658,Z6950,Z2658,Z2658⟩⟩,⟨⟨(R Z462 u12 12),Z4103,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z5216,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),Z6058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,(R Z7153 u104 104),Z2897,Z2897⟩⟩,⟨⟨Z652,(R Z4420 u127 127),Z652,Z652⟩,⟨(R u76 Z1423 76),Z5401,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2237 u108 108),(R (R Z6674 u104 104) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7392 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R Z7650 u116 116),(R u65 Z63 65)⟩,⟨Z935,Z4964,Z935,Z935⟩,⟨Z1729,Z5691,Z1729,Z1729⟩,⟨(R u64 Z2464 64),(R Z6878 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R (R Z5114 u84 84) u127 127),Z1107,Z1107⟩,⟨Z1837,Z5817,Z1837,Z1837⟩,⟨Z2675,Z7001,Z2675,Z2675⟩⟩,⟨⟨Z486,(R Z4168 u84 84),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5278,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,(R Z6294 u80 80),Z2053,Z2053⟩,⟨(R u121 Z2952 121),(R Z7255 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z702 u80 80),Z4582,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1475,(R Z5453 u127 127),Z1475,Z1475⟩,⟨(R Z2266 u12 12),(R Z6726 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3359,(R (R Z7459 u80 80) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3606,(R Z7743 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z5018,Z973,Z973⟩,⟨Z1756,Z5732,Z1756,Z1756⟩,⟨(R u121 Z2542 121),(R Z6897 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3795,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5151 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1899,(R Z5842 u127 127),Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z7061,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z538,Z4248,Z538,Z538⟩,⟨Z1362,Z5315,Z1362,Z1362⟩,⟨(R u121 Z2128 121),(R Z6382 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z7300 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4665,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5497,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2336,(R Z6764 u80 80),Z2336,Z2336⟩,⟨Z3420,(R Z7510 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R Z7561 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4708 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1605 u127 127),(R Z5550 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2404,Z6811,Z2404,Z2404⟩⟩,⟨⟨Z262,Z3665,(R (R Z7813 u108 108) u116 116),Z262⟩,⟨Z995,(R Z5055 u127 127),Z995,Z995⟩,⟨Z1797,Z5771,Z1797,Z1797⟩,⟨Z2619,(R Z6933 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z427 65),Z3880,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),(R Z5181 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5978,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u117 Z2855 117),Z7096,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z629,Z4360,Z629,Z629⟩,⟨Z1388,Z5373,Z1388,Z1388⟩,⟨Z2206,(R Z6594 u116 116),Z2206,Z2206⟩,⟨(R (R Z3120 u108 108) u128 128),Z7354,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7594,(R u65 Z34 65)⟩,⟨Z909,(R Z4916 u84 84),Z909,Z909⟩,⟨(R u65 Z1694 65),Z5665,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u127 127),(R Z6851 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z297,Z3716,(R (R Z7849 u108 108) u116 116),Z297⟩,⟨Z1077,(R (R Z5087 u84 84) u127 127),Z1077,Z1077⟩,⟨Z1825,Z5796,Z1825,Z1825⟩,⟨(R Z2662 u116 116),(R Z6957 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4128 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),(R Z5234 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7168 u108 108) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z663,Z4492,Z663,Z663⟩,⟨(R u76 Z1430 76),(R Z5407 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2241,(R Z6690 u108 108),Z2241,Z2241⟩,⟨Z3318,(R Z7400 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R Z7695 u116 116),(R u65 Z67 65)⟩,⟨Z942,(R Z4978 u127 127),Z942,Z942⟩,⟨Z1739,Z5696,Z1739,Z1739⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6885,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3756,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R Z5132 u84 84),Z1116,Z1116⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5822 u127 127),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2679,(R Z7017 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R Z515 u12 12),(R Z4179 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1328,(R Z5291 u127 127),Z1328,Z1328⟩,⟨Z2083,(R Z6322 u80 80),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7281 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨Z2310,Z6734,Z2310,Z2310⟩,⟨Z3376,(R (R (R Z7484 u80 80) u108 108) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z164,Z3613,(R Z7752 u116 116),Z164⟩,⟨Z977,Z5022,Z977,Z977⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6901,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 Z1905 117),Z5850,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7069 u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4284,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1366,Z5321,Z1366,Z1366⟩,⟨Z2151,Z6406,Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z7307,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4670 u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u126 Z1546 126),Z5506,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),(R Z6781 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R Z7526 u104 104),(R u1 Z4 1)⟩,⟨(R (R Z784 u12 12) u32 32),Z4686,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1571,Z5526,Z1571,Z1571⟩,⟨(R u126 Z2382 126),Z6795,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3637,(R (R Z7764 u108 108) u116 116),(R Z190 u84 84)⟩,⟨Z982,(R Z5035 u127 127),Z982,Z982⟩,⟨Z1765,(R Z5751 u127 127),Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),Z6919,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3837,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R (R Z5164 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨Z2830,(R Z7075 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4308,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1373,Z5338,Z1373,Z1373⟩,⟨Z2171,(R Z6434 u108 108),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z7317,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3501,Z7578,(R u65 Z22 65)⟩,⟨Z868,(R Z4728 u127 127),Z868,Z868⟩,⟨(R (R u96 Z1654 96) u128 128),Z5575,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2423,Z6818,Z2423,Z2423⟩⟩,⟨⟨Z271,Z3690,(R (R Z7825 u104 104) u116 116),Z271⟩,⟨(R Z1049 u53 53),(R Z5070 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1813,Z5777,Z1813,Z1813⟩,⟨Z2635,(R Z6939 u80 80),Z2635,Z2635⟩⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,⟨(R u96 Z1222 96),(R Z5190 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1984 7),(R Z6022 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),(R Z7116 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z641,Z4384,Z641,Z641⟩,⟨Z1393,Z5383,Z1393,Z1393⟩,⟨Z2228,(R Z6622 u116 116),Z2228,Z2228⟩,⟨(R u126 Z3209 126),(R Z7360 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7621 u116 116),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z4931,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1703 65),Z5673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u127 127),(R Z6861 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3729,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5099 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1830,Z5805,Z1830,Z1830⟩,⟨Z2668,(R Z6987 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z479 76),(R Z4142 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R Z5257 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2031,(R Z6162 u116 116),Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z7203,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z685,Z4547,Z685,Z685⟩,⟨Z1447,(R Z5417 u127 127),Z1447,Z1447⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R Z7727 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z5001 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1746,Z5705,Z1746,Z1746⟩,⟨Z2507,Z6890,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3778,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u118 118),(R Z5138 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5831 u127 127),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2684,(R Z7053 u80 80),Z2684,Z2684⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4187 u84 84) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1339,Z5301,Z1339,Z1339⟩,⟨(R u121 Z2115 121),Z6350,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7292 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),Z5482,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2321 u61 61),(R Z6743 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7493,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R Z7542 u108 108),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z4692 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1580 96),Z5533,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2390 126),Z6799,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,(R (R Z7789 u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,Z5040,Z986,Z986⟩,⟨Z1788,Z5758,Z1788,Z1788⟩,⟨Z2596,Z6923,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5172 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5866,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2842,Z7084,Z2842,Z2842⟩⟩,⟨⟨Z606,Z4328,Z606,Z606⟩,⟨Z1378,Z5356,Z1378,Z1378⟩,⟨(R Z2186 u108 108),Z6462,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3069 u127 127),Z7329,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3509,(R Z7586 u116 116),(R u65 Z27 65)⟩,⟨Z882,(R Z4732 u127 127),Z882,Z882⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5586 u127 127),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2428,Z6832,Z2428,Z2428⟩⟩,⟨⟨Z289,Z3696,(R Z7832 u116 116),Z289⟩,⟨(R u117 Z1056 117),(R Z5078 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨Z2655,Z6947,Z2655,Z2655⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R Z1231 u84 84),Z5201,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2886 64),Z7130,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z649,Z4415,Z649,Z649⟩,⟨Z1403,(R Z5396 u127 127),Z1403,Z1403⟩,⟨Z2234,(R Z6646 u116 116),Z2234,Z2234⟩,⟨(R Z3237 u61 61),(R Z7381 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R Z7630 u116 116),(R u1 Z44 1)⟩,⟨Z922,Z4946,Z922,Z922⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨Z2461,(R (R Z6874 u104 104) u108 108),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z317 7),Z3737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5108 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1834,Z5814,Z1834,Z1834⟩,⟨Z2672,Z6995,Z2672,Z2672⟩⟩,⟨⟨Z483,(R Z4154 u84 84),Z483,Z483⟩,⟨(R (R Z1310 u30 30) u58 58),Z5272,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2044,Z6238,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7236 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z699 u80 80),Z4566,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5447,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨Z3353,(R (R Z7442 u80 80) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3594,Z7738,(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z5014,Z969,Z969⟩,⟨Z1753,(R Z5716 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3784,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1894 u53 53),Z5838,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2689,Z7058,Z2689,Z2689⟩⟩,⟨⟨Z531,Z4212,Z531,Z531⟩,⟨Z1347,Z5310,Z1347,Z1347⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),(R Z7297 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4648 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1535 126),Z5492,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2330,Z6757,Z2330,Z2330⟩,⟨Z3413,(R Z7499 u116 116),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,(R (R Z7557 u104 104) u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u96 Z1585 96),Z5543,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2396,Z6807,Z2396,Z2396⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3653,(R Z7801 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z990,Z5049,Z990,Z990⟩,⟨Z1793,(R Z5767 u127 127),Z1793,Z1793⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6928 u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,(R (R Z5177 u84 84) u127 127),Z1195,Z1195⟩,⟨Z1959,Z5954,Z1959,Z1959⟩,⟨(R Z2851 u53 53),Z7089,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z621,Z4340,Z621,Z621⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨Z2194,(R Z6518 u108 108),Z2194,Z2194⟩,⟨(R u64 Z3090 64),(R Z7341 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7591,(R u65 Z31 65)⟩,⟨Z899,(R Z4911 u84 84),Z899,Z899⟩,⟨(R u1 Z1672 1),Z5661,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6841,Z2434,Z2434⟩⟩,⟨⟨Z294,Z3712,(R (R (R Z7844 u104 104) u108 108) u116 116),Z294⟩,⟨(R u117 Z1067 117),(R Z5083 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1822,Z5791,Z1822,Z1822⟩,⟨Z2659,Z6951,Z2659,Z2659⟩⟩,⟨⟨(R Z464 u12 12),Z4115,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),(R Z6082 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2898 64),(R Z7156 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z653,Z4485,Z653,Z653⟩,⟨Z1424,(R Z5402 u127 127),Z1424,Z1424⟩,⟨(R Z2238 u108 108),(R Z6678 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7393 u108 108) u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7671 u116 116),(R u65 Z64 65)⟩,⟨Z938,(R Z4965 u127 127),Z938,Z938⟩,⟨Z1734,(R Z5692 u127 127),Z1734,Z1734⟩,⟨Z2472,(R (R Z6879 u108 108) u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨Z1838,Z5818,Z1838,Z1838⟩,⟨Z2676,(R Z7007 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z491,(R Z4170 u84 84),Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),Z5283,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2054,(R Z6298 u80 80),Z2054,Z2054⟩,⟨(R u121 Z2953 121),Z7262,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z704 u80 80),Z4583,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1481,Z5462,Z1481,Z1481⟩,⟨(R Z2267 u12 12),(R Z6729 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3372,(R (R Z7466 u80 80) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3609,(R Z7746 u116 116),Z141⟩,⟨Z974,Z5019,Z974,Z974⟩,⟨Z1757,Z5733,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3799,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5152 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1900 117),Z5844,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z7063 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z545,(R Z4252 u127 127),Z545,Z545⟩,⟨Z1363,Z5318,Z1363,Z1363⟩,⟨Z2131,(R Z6386 u108 108),Z2131,Z2131⟩,⟨(R u57 Z3029 57),(R (R Z7302 u80 80) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5498 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2339,Z6770,Z2339,Z2339⟩,⟨Z3422,Z7512,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R Z7562 u108 108) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4722,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1633 96),Z5556,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2407,(R Z6813 u104 104),Z2407,Z2407⟩⟩,⟨⟨Z267,Z3670,(R Z7815 u116 116),Z267⟩,⟨Z996,(R Z5056 u127 127),Z996,Z996⟩,⟨Z1799,Z5772,Z1799,Z1799⟩,⟨Z2620,(R Z6934 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),(R (R Z5182 u84 84) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5986,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2857,Z7097,Z2857,Z2857⟩⟩,⟨⟨Z631,Z4363,Z631,Z631⟩,⟨Z1389,Z5375,Z1389,Z1389⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨(R (R Z3121 u108 108) u116 116),Z7355,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7595 u116 116),Z35⟩,⟨Z910,(R Z4918 u84 84),Z910,Z910⟩,⟨(R u65 Z1695 65),Z5666,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R Z6854 u116 116),Z2449,Z2449⟩⟩,⟨⟨Z298,Z3719,(R (R Z7851 u108 108) u116 116),Z298⟩,⟨Z1079,(R Z5090 u84 84),Z1079,Z1079⟩,⟨Z1826,Z5797,Z1826,Z1826⟩,⟨(R Z2663 u116 116),Z6960,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z472,(R Z4130 u84 84),Z472,Z472⟩,⟨(R u121 Z1271 121),Z5248,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2021 71),Z6122,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7174,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4506,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5410,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2243,(R (R Z6694 u108 108) u116 116),Z2243,Z2243⟩,⟨Z3320,(R Z7401 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R Z7703 u116 116),(R u65 Z68 65)⟩,⟨Z943,Z4995,Z943,Z943⟩,⟨Z1740,(R Z5697 u127 127),Z1740,Z1740⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6886 u80 80),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z3757,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,(R Z5133 u84 84),Z1119,Z1119⟩,⟨(R (R Z1866 u104 104) u108 108),Z5825,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2680,(R Z7020 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R Z517 u12 12),(R Z4180 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1331,Z5292,Z1331,Z1331⟩,⟨(R u57 Z2086 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7284 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4596,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z5471,Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6735,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z7489,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3620,Z7753,(R Z166 u12 12)⟩,⟨Z978,Z5027,Z978,Z978⟩,⟨Z1761,(R Z5742 u127 127),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6907,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5158 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1911 117),(R Z5851 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7070 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z586 76),Z4288,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1367,Z5324,Z1367,Z1367⟩,⟨(R (R Z2157 u46 46) u58 58),Z6410,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4671 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R Z5507 u127 127),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z6782 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R Z7518 u108 108),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7528,(R u1 Z5 1)⟩,⟨Z811,Z4687,Z811,Z811⟩,⟨(R Z1574 u32 32),Z5530,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2384 126),Z6796,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z194,Z3641,(R Z7766 u116 116),Z194⟩,⟨Z983,Z5036,Z983,Z983⟩,⟨Z1771,(R Z5752 u127 127),Z1771,Z1771⟩,⟨(R Z2584 u58 58),Z6920,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3840,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u71 Z1167 71),(R Z5169 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,Z5860,Z1928,Z1928⟩,⟨Z2831,(R (R Z7077 u80 80) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z4311 u127 127),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1375,(R Z5339 u127 127),Z1375,Z1375⟩,⟨Z2180,Z6438,Z2180,Z2180⟩,⟨(R u121 Z3058 121),(R Z7318 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3503,Z7581,(R u65 Z23 65)⟩,⟨Z875,(R Z4729 u127 127),Z875,Z875⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5579,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2425,Z6820,Z2425,Z2425⟩⟩,⟨⟨Z286,Z3691,(R Z7827 u108 108),Z286⟩,⟨Z1051,(R Z5071 u84 84),Z1051,Z1051⟩,⟨Z1814,(R Z5778 u127 127),Z1814,Z1814⟩,⟨Z2637,(R (R Z6941 u80 80) u104 104),Z2637,Z2637⟩⟩,⟨⟨Z446,Z4064,Z446,Z446⟩,⟨(R u96 Z1223 96),(R (R Z5191 u84 84) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1986 7),Z6030,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7120,Z2878,Z2878⟩⟩,⟨⟨Z644,Z4396,Z644,Z644⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨Z2230,Z6626,Z2230,Z2230⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7375 u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R (R Z7625 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z915,Z4935,Z915,Z915⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6864 u104 104),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z3732,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1099 u54 54),(R Z5100 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1831,(R Z5806 u127 127),Z1831,Z1831⟩,⟨Z2669,(R Z6990 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z480 76),(R Z4148 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z6178,Z2038,Z2038⟩,⟨(R u57 Z2945 57),(R Z7213 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z686,Z4548,Z686,Z686⟩,⟨Z1461,Z5425,Z1461,Z1461⟩,⟨Z2250,Z6715,Z2250,Z2250⟩,⟨Z3339,(R Z7413 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R (R Z7728 u108 108) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z5010,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1749,(R Z5706 u127 127),Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6891,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3780,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u118 118),(R Z5141 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1871,Z5835,Z1871,Z1871⟩,⟨Z2685,Z7054,Z2685,Z2685⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4188 u84 84) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1340,(R Z5302 u127 127),Z1340,Z1340⟩,⟨(R u121 Z2117 121),Z6354,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4631,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2323,(R Z6746 u116 116),Z2323,Z2323⟩,⟨Z3388,Z7494,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,(R Z7544 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4699,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1581 96),Z5540,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2391 126),(R Z6802 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,(R (R Z7792 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z987,(R Z5041 u127 127),Z987,Z987⟩,⟨Z1790,Z5759,Z1790,Z1790⟩,⟨(R (R Z2607 u116 116) u118 118),Z6924,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5173 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5867 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2846 u53 53),Z7085,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z609,Z4332,Z609,Z609⟩,⟨Z1379,Z5357,Z1379,Z1379⟩,⟨Z2187,(R Z6486 u116 116),Z2187,Z2187⟩,⟨Z3071,(R Z7330 u116 116),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,Z7588,(R u65 Z28 65)⟩,⟨Z887,(R Z4904 u84 84),Z887,Z887⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨Z2429,(R Z6835 u108 108),Z2429,Z2429⟩⟩,⟨⟨Z290,Z3707,(R (R Z7835 u104 104) u116 116),Z290⟩,⟨(R u117 Z1058 117),(R Z5079 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R Z5787 u127 127),Z1818,Z1818⟩,⟨Z2656,Z6948,Z2656,Z2656⟩⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨(R u7 Z1993 7),Z6050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z7135 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨Z1409,Z5397,Z1409,Z1409⟩,⟨Z2235,(R Z6654 u104 104),Z2235,Z2235⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7388 u104 104) u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R Z7641 u116 116),(R u1 Z45 1)⟩,⟨Z924,Z4950,Z924,Z924⟩,⟨Z1724,(R Z5686 u127 127),Z1724,Z1724⟩,⟨(R u64 Z2462 64),(R Z6875 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3739,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5112 u84 84),Z1103,Z1103⟩,⟨Z1835,(R Z5815 u127 127),Z1835,Z1835⟩,⟨Z2673,(R Z6996 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z484,(R Z4160 u84 84),Z484,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),Z5275,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2047,(R Z6274 u104 104),Z2047,Z2047⟩,⟨(R u121 Z2949 121),(R Z7246 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z700 u80 80),Z4568,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5448,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z6720,Z2259,Z2259⟩,⟨Z3355,(R Z7444 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,(R Z7739 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,Z5015,Z971,Z971⟩,⟨Z1754,(R Z5724 u127 127),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6895,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3792,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1895 u53 53),Z5840,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2691,Z7059,Z2691,Z2691⟩⟩,⟨⟨Z532,Z4235,Z532,Z532⟩,⟨Z1349,(R Z5311 u127 127),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z7298 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1536 126),(R Z5493 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2332,(R Z6759 u104 104),Z2332,Z2332⟩,⟨Z3415,Z7501,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R Z7558 u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5548,Z1590,Z1590⟩,⟨Z2401,Z6808,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R (R Z7808 u104 104) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z992,(R Z5050 u127 127),Z992,Z992⟩,⟨Z1794,Z5768,Z1794,Z1794⟩,⟨Z2613,Z6929,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),(R Z5178 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1968,(R Z5970 u80 80),Z1968,Z1968⟩,⟨(R u117 Z2852 117),(R Z7090 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z625,Z4344,Z625,Z625⟩,⟨Z1386,Z5371,Z1386,Z1386⟩,⟨Z2196,(R Z6526 u116 116),Z2196,Z2196⟩,⟨(R Z3095 u58 58),(R Z7351 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7592 u104 104),(R u65 Z32 65)⟩,⟨Z907,(R Z4914 u84 84),Z907,Z907⟩,⟨(R u65 Z1689 65),(R Z5662 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,(R Z6843 u104 104),Z2438,Z2438⟩⟩,⟨⟨Z295,Z3713,(R (R Z7846 u104 104) u116 116),Z295⟩,⟨Z1070,(R Z5085 u84 84),Z1070,Z1070⟩,⟨Z1823,Z5793,Z1823,Z1823⟩,⟨(R Z2660 u116 116),Z6952,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z4116,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),(R Z5221 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R Z6094 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7158 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z654,Z4487,Z654,Z654⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5405,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2239 u108 108),(R (R Z6682 u104 104) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7398 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R (R Z7680 u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z940,Z4976,Z940,Z940⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨(R u64 Z2473 64),(R Z6881 u116 116),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3753,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R Z5128 u84 84),Z1113,Z1113⟩,⟨Z1839,Z5820,Z1839,Z1839⟩,⟨Z2677,Z7009,Z2677,Z2677⟩⟩,⟨⟨Z493,(R Z4172 u84 84),Z493,Z493⟩,⟨Z1316,(R Z5284 u127 127),Z1316,Z1316⟩,⟨Z2055,(R Z6306 u80 80),Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z7263 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨Z1484,(R Z5463 u127 127),Z1484,Z1484⟩,⟨(R Z2268 u12 12),Z6732,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3373,(R (R Z7472 u80 80) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3610,(R Z7749 u104 104),(R Z162 u12 12)⟩,⟨Z975,(R Z5020 u127 127),Z975,Z975⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6899 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3818,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5154 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1902,Z5845,Z1902,Z1902⟩,⟨(R u117 Z2764 117),(R Z7064 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z574 76),Z4256,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1364,Z5319,Z1364,Z1364⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R (R Z7303 u80 80) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1544 126),Z5501,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2342 u125 125),(R Z6779 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z7564 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4723,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u96 Z1634 96),Z5564,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2411,(R Z6814 u108 108),Z2411,Z2411⟩⟩,⟨⟨Z268,Z3675,(R Z7821 u116 116),Z268⟩,⟨Z1023,(R Z5063 u84 84),Z1023,Z1023⟩,⟨Z1803,(R Z5773 u127 127),Z1803,Z1803⟩,⟨Z2623,(R Z6936 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),(R Z3903 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),(R Z5184 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5998,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2858,(R Z7105 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z632,Z4364,Z632,Z632⟩,⟨Z1390,Z5377,Z1390,Z1390⟩,⟨Z2212,(R Z6610 u104 104),Z2212,Z2212⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7357 u104 104),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,Z7596,(R u1 Z36 1)⟩,⟨(R Z911 u84 84),(R Z4919 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1698 65),Z5670,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u127 127),Z6856,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3725,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5093 u84 84),Z1082,Z1082⟩,⟨Z1827,Z5799,Z1827,Z1827⟩,⟨(R Z2664 u116 116),Z6961,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z476,(R Z4131 u84 84),Z476,Z476⟩,⟨(R u121 Z1274 121),Z5251,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z6126,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7185,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4508,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1433 96),(R Z5411 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2244,(R Z6698 u108 108),Z2244,Z2244⟩,⟨Z3323,(R Z7403 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R Z7716 u116 116),(R u65 Z69 65)⟩,⟨Z956,Z4996,Z956,Z956⟩,⟨Z1741,Z5699,Z1741,Z1741⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6887,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z3763,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),(R Z5135 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5826,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2681,(R (R Z7029 u104 104) u116 116),Z2681,Z2681⟩⟩,⟨⟨(R Z518 u12 12),(R Z4182 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1336,Z5296,Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R (R Z6334 u80 80) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1495 u125 125),(R Z5472 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6737,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3632,(R Z7754 u104 104),(R u76 Z178 76)⟩,⟨Z979,(R Z5028 u127 127),Z979,Z979⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨Z2560,(R Z6915 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z344 7),Z3825,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5159 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1914 117),(R Z5852 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7072 u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4292,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1369,Z5325,Z1369,Z1369⟩,⟨(R (R Z2159 u46 46) u58 58),Z6418,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7309,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4672 u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1564,(R Z5508 u127 127),Z1564,Z1564⟩,⟨(R Z2347 u125 125),(R Z6786 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7520 u116 116),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R Z7529 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1577 u32 32),(R Z5531 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2386 126),Z6797,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,(R Z7768 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z984,Z5037,Z984,Z984⟩,⟨Z1773,Z5754,Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z6921,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5170 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,(R Z5861 u127 127),Z1931,Z1931⟩,⟨Z2832,(R (R Z7078 u80 80) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4312 u127 127),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1376,Z5352,Z1376,Z1376⟩,⟨(R Z2183 u108 108),(R Z6442 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3059 121),Z7320,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7584 u108 108),(R u65 Z25 65)⟩,⟨Z877,(R Z4730 u127 127),Z877,Z877⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5584,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2426,Z6821,Z2426,Z2426⟩⟩,⟨⟨Z287,Z3692,(R (R Z7828 u108 108) u116 116),Z287⟩,⟨(R u117 Z1053 117),(R (R Z5072 u84 84) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨Z2651,(R (R Z6942 u80 80) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,⟨Z1224,(R (R Z5192 u84 84) u127 127),Z1224,Z1224⟩,⟨(R u7 Z1987 7),Z6038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,(R Z7126 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z646,Z4412,Z646,Z646⟩,⟨Z1396,(R Z5389 u127 127),Z1396,Z1396⟩,⟨Z2232,(R Z6634 u104 104),Z2232,Z2232⟩,⟨(R u64 Z3221 64),(R Z7378 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7627 u108 108),(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R Z4936 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1706,(R Z5679 u127 127),Z1706,Z1706⟩,⟨Z2459,(R Z6865 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5101 u84 84) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1832,Z5809,Z1832,Z1832⟩,⟨Z2670,Z6992,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z481 76),(R Z4150 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1282,(R Z5267 u127 127),Z1282,Z1282⟩,⟨Z2041,(R Z6226 u116 116),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z7217,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z687,(R Z4552 u127 127),Z687,Z687⟩,⟨(R (R Z1469 u30 30) u61 61),Z5428,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,(R Z6716 u80 80),Z2253,Z2253⟩,⟨Z3351,(R (R Z7418 u80 80) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R Z7730 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z5011 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1750,(R Z5707 u127 127),Z1750,Z1750⟩,⟨(R u57 Z2521 57),Z6892,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3782,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨Z1873,(R Z5836 u127 127),Z1873,Z1873⟩,⟨Z2686,Z7055,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z526 76),Z4196,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6358,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7294 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4643,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5489,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2325,Z6751,Z2325,Z2325⟩,⟨Z3390,(R Z7497 u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R Z7553 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4700,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1582 96),(R Z5541 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2393 126),(R Z6804 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3649,(R Z7798 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z988,Z5045,Z988,Z988⟩,⟨Z1791,(R Z5760 u127 127),Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u118 118),Z6925,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5175 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1955,(R Z5868 u127 127),Z1955,Z1955⟩,⟨(R Z2848 u53 53),Z7087,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z615,Z4334,Z615,Z615⟩,⟨Z1381,Z5361,Z1381,Z1381⟩,⟨(R Z2188 u108 108),Z6502,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3088 64),Z7332,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3515,Z7589,(R u65 Z29 65)⟩,⟨Z895,(R Z4905 u84 84),Z895,Z895⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,(R Z6837 u116 116),Z2431,Z2431⟩⟩,⟨⟨Z291,Z3708,(R (R Z7838 u108 108) u116 116),Z291⟩,⟨(R u117 Z1062 117),(R Z5081 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1819,(R Z5788 u127 127),Z1819,Z1819⟩,⟨Z2657,Z6949,Z2657,Z2657⟩⟩,⟨⟨(R Z461 u12 12),Z4096,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5207 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z6054,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2895 64),(R Z7143 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z651,(R Z4419 u127 127),Z651,Z651⟩,⟨(R u96 Z1421 96),Z5398,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2236 u108 108),(R Z6666 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7390 u104 104) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R Z7648 u108 108),(R u65 Z62 65)⟩,⟨Z926,(R Z4951 u127 127),Z926,Z926⟩,⟨Z1726,Z5687,Z1726,Z1726⟩,⟨Z2463,(R (R Z6876 u104 104) u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z3741,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5113 u84 84),Z1105,Z1105⟩,⟨Z1836,(R Z5816 u127 127),Z1836,Z1836⟩,⟨Z2674,(R Z6999 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z485,(R Z4164 u84 84),Z485,Z485⟩,⟨(R Z1312 u58 58),(R Z5276 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2052,(R Z6286 u116 116),Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7254,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z701 u80 80),Z4571,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1473 u61 61),Z5452,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u12 12),Z6724,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3357,(R (R Z7451 u80 80) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,Z7742,(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z5016,Z972,Z972⟩,⟨Z1755,Z5730,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6896 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3793,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1897 u53 53),Z5841,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z7060,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z535,Z4247,Z535,Z535⟩,⟨Z1358,(R Z5312 u127 127),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6374,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7299 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4655,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5494,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2334,(R Z6762 u116 116),Z2334,Z2334⟩,⟨Z3417,Z7503,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R (R Z7559 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4707 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,Z5549,Z1591,Z1591⟩,⟨Z2402,Z6809,Z2402,Z2402⟩⟩,⟨⟨Z247,Z3663,(R (R Z7810 u104 104) u116 116),Z247⟩,⟨Z994,Z5054,Z994,Z994⟩,⟨Z1796,Z5769,Z1796,Z1796⟩,⟨Z2616,(R Z6932 u80 80),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z5180 u84 84),Z1205,Z1205⟩,⟨(R (R Z1971 u104 104) u118 118),Z5974,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u117 Z2854 117),(R Z7091 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z628,Z4348,Z628,Z628⟩,⟨Z1387,(R Z5372 u127 127),Z1387,Z1387⟩,⟨Z2198,(R Z6562 u116 116),Z2198,Z2198⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7353,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R Z7593 u108 108),(R u65 Z33 65)⟩,⟨Z908,(R Z4915 u84 84),Z908,Z908⟩,⟨(R u65 Z1692 65),Z5663,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R Z6846 u116 116),Z2440,Z2440⟩⟩,⟨⟨Z296,Z3715,(R (R Z7848 u104 104) u116 116),Z296⟩,⟨Z1076,(R Z5086 u84 84),Z1076,Z1076⟩,⟨Z1824,Z5794,Z1824,Z1824⟩,⟨(R Z2661 u116 116),(R Z6955 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4120 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z7165 u104 104) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z657,Z4488,Z657,Z657⟩,⟨(R u96 Z1427 96),Z5406,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2240 u108 108),(R Z6686 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7399 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R (R Z7683 u108 108) u116 116),(R u65 Z66 65)⟩,⟨Z941,Z4977,Z941,Z941⟩,⟨Z1738,Z5695,Z1738,Z1738⟩,⟨(R u64 Z2474 64),Z6884,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3754,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5131 u84 84),Z1114,Z1114⟩,⟨Z1848,Z5821,Z1848,Z1848⟩,⟨Z2678,(R Z7014 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R Z514 u12 12),(R Z4177 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5290,Z1322,Z1322⟩,⟨Z2056,(R Z6318 u80 80),Z2056,Z2056⟩,⟨(R u121 Z2956 121),(R Z7276 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4588 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5466,Z1485,Z1485⟩,⟨Z2295,(R Z6733 u80 80),Z2295,Z2295⟩,⟨Z3375,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3611,Z7751,(R Z163 u12 12)⟩,⟨Z976,Z5021,Z976,Z976⟩,⟨Z1759,(R Z5737 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3822,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5155 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1903 117),(R Z5846 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7068 u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z575 76),Z4260,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1365,Z5320,Z1365,Z1365⟩,⟨Z2140,(R Z6394 u116 116),Z2140,Z2140⟩,⟨(R u57 Z3031 57),(R (R Z7305 u80 80) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z754 u80 80),Z4668,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u126 Z1545 126),(R Z5502 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2344 u125 125),(R Z6780 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,Z7514,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7568,(R u65 Z20 65)⟩,⟨Z859,Z4724,Z859,Z859⟩,⟨(R u96 Z1637 96),Z5570,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z6815,Z2413,Z2413⟩⟩,⟨⟨Z269,Z3677,(R (R Z7823 u104 104) u108 108),Z269⟩,⟨Z1044,(R Z5066 u84 84),Z1044,Z1044⟩,⟨Z1805,Z5774,Z1805,Z1805⟩,⟨Z2632,(R Z6937 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),(R Z4052 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R Z5185 u84 84),Z1212,Z1212⟩,⟨Z1977,(R Z6010 u104 104),Z1977,Z1977⟩,⟨(R u117 Z2863 117),Z7110,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z635,(R Z4368 u127 127),Z635,Z635⟩,⟨Z1391,Z5380,Z1391,Z1391⟩,⟨Z2215,(R Z6614 u108 108),Z2215,Z2215⟩,⟨(R u126 Z3205 126),(R Z7358 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7602,(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R (R Z4920 u84 84) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1700 65),(R Z5671 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),(R Z6858 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3726,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5095 u84 84),Z1088,Z1088⟩,⟨Z1828,Z5800,Z1828,Z1828⟩,⟨Z2665,(R Z6969 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z477 76),(R Z4132 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),Z5252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z6138,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7186 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4510 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),Z5415,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2245,(R Z6702 u116 116),Z2245,Z2245⟩,⟨Z3324,(R (R Z7407 u80 80) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R Z7721 u116 116),(R u65 Z70 65)⟩,⟨Z958,Z4999,Z958,Z958⟩,⟨Z1743,Z5700,Z1743,Z1743⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z6888,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3775,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),(R Z5136 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5827 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2682,(R (R Z7032 u108 108) u116 116),Z2682,Z2682⟩⟩,⟨⟨Z519,(R Z4183 u84 84),Z519,Z519⟩,⟨Z1337,(R Z5297 u127 127),Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R Z6338 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4618 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),Z5479,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6738,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7491,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3633,(R Z7757 u116 116),(R u76 Z182 76)⟩,⟨Z980,Z5029,Z980,Z980⟩,⟨Z1763,(R Z5746 u127 127),Z1763,Z1763⟩,⟨Z2576,(R Z6917 u80 80),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z361 71),Z3830,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5162 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1919,Z5854,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7073 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4295,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1370,(R Z5326 u127 127),Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),Z6422,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7310,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z782 u32 32),Z4676,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1565,Z5522,Z1565,Z1565⟩,⟨(R u126 Z2377 126),(R (R Z6791 u80 80) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z7522,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42685 ok42685)
