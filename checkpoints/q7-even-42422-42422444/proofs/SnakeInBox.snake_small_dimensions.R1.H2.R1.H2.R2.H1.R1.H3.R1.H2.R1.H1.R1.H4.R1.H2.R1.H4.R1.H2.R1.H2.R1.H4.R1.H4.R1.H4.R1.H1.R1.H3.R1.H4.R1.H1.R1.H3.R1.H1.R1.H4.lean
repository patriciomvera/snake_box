import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 136349911646236) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8043744298613848326220) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 7674593214670058078230) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 221195) (lf 105565196967988) (lf 221195) (lf 221195)) (node (lf 3825606693) (lf 1035933479491911732) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 7453178234893030866952) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 7305703374689027883040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 126456723234918) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 954863183272247350) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 7969930263337716285448) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260687) (lf 855775192826708006) (lf 3260687) (lf 3260687))) (node (node (lf 14563942549) (lf 131957099946090) (lf 14563942549) (lf 14563942549)) (node (lf 100617260679318) (lf 981901279884951636) (lf 100617260679318) (lf 100617260679318)) (node (lf 5973385289) (lf 882782497342423052) (lf 5973385289) (lf 5973385289)) (node (lf 3244351) (lf 936859778536783928) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 819749695013699628) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943859833552900) (lf 8634112170965712289876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1071984270166999238) (lf 6051252716781923729434) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112710479126669) (lf 136351522545716) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438613270563) (lf 954862083760619572) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478159274122) (lf 8781388844198808289288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 8191102056431446442020) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 9328951368) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 1117021362663014454) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 8560181054193896308774) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 864791194482688028) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824091) (lf 126456722931812) (lf 12550824091) (lf 12550824091)) (node (lf 120410684874907) (lf 675621311724306452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408201) (lf 8560199085085080240196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 819740897712504843) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 918828887084433452) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1117021365078933594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 747682204297248794) (lf 1925227) (lf 1925227))) (node (node (lf 385031) (lf 131953610252342) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 131953475747892) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 792708304966385672) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712007896) (lf 891802890870915108) (lf 16712007896) (lf 16712007896))) (node (node (lf 10182981059645083369476) (lf 981901273039798283) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 131953878171706) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 7305604284502109274124) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260711) (lf 882802288551723056) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 981890282352754716) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864793395117523100) (lf 136353132675144) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 14967038111) (lf 7674566191972782178324) (lf 14967038111) (lf 14967038111)) (lf 3375445))) (node (node (node (lf 1105927) (lf 94567328710700) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 7896026217641687826484) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 5682263782215928414216) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833839) (lf 1044919782925074458) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 136351924568075) (lf 1433759) (lf 1433759)) (node (lf 11611185293) (lf 981890284097585206) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 1071931485487300616) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 136353804247126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517749035156) (lf 112163071557704) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881991) (lf 7231862344203410636812) (lf 122610110881991) (lf 122610110881991)) (node (lf 3391797) (lf 891817184522125368) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 918820092602056732) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 1053962166686400584) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 7453340371076686266388) (lf 15772475619) (lf 15772475619)) (lf 3473755)))) (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 1117021360918183964) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 136353132871756) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 909809593067438102) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 918833285130780683) (lf 1269899) (lf 1269899)) (node (lf 7046897701) (lf 918833285130944564) (lf 7046897701) (lf 7046897701)) (node (lf 99740291179273090748661770) (lf 6493974564656153624584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 936836688792453152) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 16644571147) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 1117009268034928694) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 8781695088973470040072) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195157) (lf 936839987327336486) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 6641602571436743295004) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 171527639580724) (lf 131955623985236) (lf 171527639580724) (lf 171527639580724)) (node (lf 16711885015) (lf 1044912086343680012) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 972891874627551288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 864793394579718188) (lf 12013854883) (lf 12013854883)) (node (lf 116561924366530) (lf 136355549708372) (lf 116561924366530) (lf 116561924366530)) (node (lf 1908841) (lf 7231844337501482516506) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 105565331185718) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 1117009267900710964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7305676355290286866468) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 16644104264) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 963875885856505914) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 8559955859918876213260) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 8781559997477323096102) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 7896026204447548293148) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1053968769527660646) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 6125012668180596998164) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 8560289157077627813956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 105563585478663) (lf 2483200005) (lf 2483200005)) (node (lf 98967120789636) (lf 136350985158700) (lf 98967120789636) (lf 98967120789636)) (node (lf 1035941177349128326) (lf 16644964452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 765696602806763546) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81605370723245044590002182) (lf 102259413696523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 1080992565509832756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7674638242969750470664) (lf 5436465227) (lf 5436465227)) (node (lf 1818814) (lf 1044925280483213348) (lf 1818814) (lf 1818814))) (node (node (lf 117110136283283) (lf 1035944471588290644) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 1117009268303364154) (lf 12550824083) (lf 12550824083)) (node (lf 118761551593620) (lf 8781343810401557757964) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162411) (lf 972874282441310256) (lf 3162411) (lf 3162411))) (node (node (lf 10805813403) (lf 131954281512988) (lf 10805813403) (lf 10805813403)) (node (lf 1432179320012783646) (lf 1035944469373550664) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 778321) (lf 7453223277486374420500) (lf 778321) (lf 778321)) (lf 3490133))) (node (node (node (lf 581639) (lf 954857688331354156) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 1080963978207084596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 666607515399782408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493358686254) (lf 7453376403172240179226) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 116561118552148) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 131954281726006) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7674728314962298044424) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 6494019617145101828134) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 136354072313867) (lf 14429642899) (lf 14429642899)) (node (lf 34638441930775) (lf 12885721160) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 8560027917512914272268) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522869) (lf 891820483057057848) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 954848889621086236) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 128649974808648) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 12953329809) (lf 810742495758942252) (lf 12953329809) (lf 12953329809)) (node (lf 46734412128323) (lf 1080981572540874836) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643239) (lf 7674701301061115166742) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217707533) (lf 963869282075574283) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046832137) (lf 98962757976116) (lf 7046832137) (lf 7046832137)) (node (lf 120410282221763) (lf 6272631650169745866760) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507191877809) (lf 6272640672762163413028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 116557292929096) (lf 14027202705) (lf 14027202705)) (node (lf 3288702993) (lf 1080981570527608886) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 6051198665889813790732) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 1071947978161717286) (lf 3162391) (lf 3162391))) (node (node (lf 118757994430600) (lf 774704904525938716) (lf 118757994430600) (lf 118757994430600)) (node (lf 1414164371814629418) (lf 1035945574925123670) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 7969876222341210996748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260741) (lf 1044953867785797688) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 918839888643194924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1035945568885309526) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258185) (lf 6125057707475405668378) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046286980976582794) (lf 954863182198259723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 8634040095779488186420) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 7674593206973476683784) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 792723698129174564) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 112159514984524) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 136352328269882) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 8560081977201117233194) (lf 3178785) (lf 3178785))) (node (node (lf 8043618171440365453450) (lf 1116992773615435804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532077) (lf 16644964544) (lf 1532077) (lf 1532077)) (node (lf 6376087631) (lf 7453178241490100633620) (lf 6376087631) (lf 6376087631)) (node (lf 3375437) (lf 8560262136579375169606) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 11074084997) (lf 11074084997)) (node (lf 3154436131) (lf 8634058105779951190060) (lf 3154436131) (lf 3154436131)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7969759136447480545306) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433745) (lf 963872580610506763) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 7527109351664846848054) (lf 11879686315) (lf 11879686315)) (node (lf 5302214727) (lf 855758700152291336) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 136353670029396) (lf 14295408773) (lf 14295408773)) (node (lf 1387139475112869924) (lf 1117012566838296634) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 720652909951582220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309867) (lf 7305793455477668479024) (lf 3309867) (lf 3309867))) (node (node (lf 10805813397) (lf 963856087936204828) (lf 10805813397) (lf 10805813397)) (node (lf 12953575611) (lf 981902372551442504) (lf 12953575611) (lf 12953575611)) (node (lf 729121) (lf 765693304271880212) (lf 729121) (lf 729121)) (lf 3424599))) (node (node (node (lf 1630343) (lf 1035922479140667403) (lf 1630343) (lf 1630343)) (node (lf 2617548809) (lf 7896044232040197341236) (lf 2617548809) (lf 2617548809)) (node (lf 57730333810761) (lf 675614714654539784) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090831) (lf 7305649331493499338784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 117660630179926) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 963870381587365942) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7453376393276635529224) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 792724797640802342) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551422750854) (lf 16107233380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 16644571208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962176150) (lf 7674593209172499939340) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211577) (lf 1044942872669356088) (lf 3211577) (lf 3211577))) (node (node (lf 10805829783) (lf 963856088875843612) (lf 10805829783) (lf 10805829783)) (node (lf 12953460897) (lf 131956831207496) (lf 12953460897) (lf 12953460897)) (node (lf 1603338648727339044) (lf 6125057705276382412822) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8633886968994110799916) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 1035944469373681748) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7674737329858134196246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 1035926877187244043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10920940896786848186376) (lf 136351522029620) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8043708269824413548682) (lf 7305649318299359805448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124760752) (lf 7231871364596804927524) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 117657073008712) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 1035927976699265078) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586579) (lf 666609714423037964) (lf 6107586579) (lf 6107586579)) (node (lf 3293463) (lf 7453367402570055188518) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 810733699665920028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325107) (lf 119859653148762) (lf 12819325107) (lf 12819325107)) (node (lf 1558295504352788506) (lf 5903633724897170210836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 1035933478955040812) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 1117019165787209814) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108036326) (lf 7453223280784909303834) (lf 16108036326) (lf 16108036326))) (node (node (lf 385041) (lf 981884783653765174) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 1080983769416679476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 6494019600652427411464) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 8560081973902582349860) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 136353133191244) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 981886979388538938) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 6125012663782550487052) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293473) (lf 1044928579018096682) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 105563585839132) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581213) (lf 112156897542216) (lf 1581213) (lf 1581213)) (node (lf 122610245099679) (lf 720657307998093332) (lf 122610245099679) (lf 122610245099679)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 6912598055) (lf 136355549380652) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 6272523563778688778248) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207784521898) (lf 7453277323980437848090) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695883) (lf 1035930175722176523) (lf 1695883) (lf 1695883)) (node (lf 11611234445) (lf 1116994974383554614) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 936823494652919816) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 7674755351953225105444) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 981902375839809622) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 1080990366889197626) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 7674566187574735667212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457325) (lf 7969903263730184568880) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 131951864905756) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 131955757334600) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 909808493555810324) (lf 7181475939) (lf 7181475939)) (lf 3277145))) (node (node (node (lf 9731907717) (lf 136350984929291) (lf 9731907717) (lf 9731907717)) (node (lf 7046832167) (lf 954868686199095348) (lf 7046832167) (lf 7046832167)) (node (lf 99135754527527676485877828) (lf 7674521149379438624776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175194319) (lf 747685502832132128) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288604689) (lf 12886007908) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 131953609736246) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 7674755336560062316552) (lf 5436448841) (lf 5436448841)) (node (lf 3326221) (lf 7674638259462424887334) (lf 3326221) (lf 3326221))) (node (node (lf 10805764233) (lf 1053968765702455398) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 1035940077366984780) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 8560054939110678544396) (lf 1777753) (lf 1777753)) (node (lf 3506491) (lf 972886377069330488) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 981870487385358364) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 16644964424) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7453223278585886048278) (lf 1892455) (lf 1892455)) (lf 3359079))))) (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7453277321781414592534) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 105565196288011) (lf 352267) (lf 352267)) (node (lf 3288637449) (lf 1053947878001426484) (lf 3288637449) (lf 3288637449)) (node (lf 50033081294923) (lf 7674539163777948139528) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 7453277327278972731424) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879456909) (lf 16107700359) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8486457137089800208438) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773452) (lf 8560226073697495678984) (lf 131955422773452) (lf 131955422773452)) (node (lf 3293455) (lf 882796790993584166) (lf 3293455) (lf 3293455))) (node (node (lf 14563844233) (lf 136355146457194) (lf 14563844233) (lf 14563844233)) (node (lf 104465886920854) (lf 116561118265428) (lf 104465886920854) (lf 104465886920854)) (node (lf 1549287205854937160) (lf 891789696731381772) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3277119) (lf 972888576092618808) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 7527091331768779194412) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 1117019165652992084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071984270166999206) (lf 6125039693076896153626) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552868493) (lf 136351521865739) (lf 112711552868493) (lf 112711552868493)) (node (lf 58826892337187) (lf 8486457135990288580660) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 8560036937906308562980) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 126452897726536) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 136355549462582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (node (lf 3277083) (lf 7674755353052736733222) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 819740898920677404) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550758555) (lf 128655746220132) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 7010438369321756573716) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457353) (lf 7969930296323065118788) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 954857684640268332) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768226848774) (lf 136355549757530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 7453232287984164061210) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 131953610285110) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 136351522258996) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 7231916385199915925512) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040845503) (lf 909817289648832548) (lf 16040845503) (lf 16040845503))) (node (node (lf 10182981059645553156100) (lf 981901276328181844) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12282388643) (lf 136351924682810) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 7453178237092054122508) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309863) (lf 891809487940681776) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 105563586068508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 963886874261880904) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 6125057704176870785044) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391829))) (node (node (node (lf 73735) (lf 918828891312324652) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 819754094939258932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 5903624711100845686792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493627318350) (lf 7453340374375221149722) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1695903) (lf 136351925231674) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 105565330898998) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7453340364479616499720) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 8560262117887677497380) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 136353803845643) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 116561118134344) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7305649320498383061004) (lf 122610110881943) (lf 122610110881943)) (node (lf 3424565) (lf 909831583300042808) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 131956025802824) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 7305793440084505690132) (lf 15504007363) (lf 15504007363)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 136355549249564) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 1117019165116121164) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118569510) (lf 936831191234314262) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1400971) (lf 954862086109429812) (lf 1400971) (lf 1400971)) (node (lf 7046733833) (lf 954862082686779444) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 720650710928326664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 1044923081459957792) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 16644571275) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 8043744286519220420662) (lf 16040452263) (lf 16040452263)) (node (lf 131955422773392) (lf 5534689831825006821388) (lf 131955422773392) (lf 131955422773392)) (node (lf 3227925) (lf 972868784883171366) (lf 3227925) (lf 3227925))) (node (node (lf 118757994446996) (lf 864785696924467228) (lf 118757994446996) (lf 118757994446996)) (node (lf 1531963) (lf 136353670496340) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 7453340366678639755276) (lf 16711885013) (lf 16711885013)) (node (lf 3178821) (lf 999913472794427448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 837764093523214380) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 981902373222563926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498697) (lf 7305631313796454940698) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 100064618414134) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 8043744285419708792884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 7231871349203642138632) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 7453250307880231714852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 16644137032) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564880016) (lf 981890284366020666) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569875) (lf 8781316788803793485836) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 8191291208715307974694) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 819740900799725596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 136354878455910) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 693635710233821204) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 8781695121958818873412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 105563585478667) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 8486421102795223040044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 1117021365884239974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 7305676349792728727578) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 102263910105146) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 1117021362528796724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 7969786148149640167432) (lf 5436465223) (lf 5436465223)) (node (lf 15973728446) (lf 1071946878650089508) (lf 15973728446) (lf 15973728446))) (node (node (lf 12147990677) (lf 1053958870366240852) (lf 12147990677) (lf 12147990677)) (node (lf 6863008549520194945170) (lf 8043744288718243676218) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 6051252709085342334988) (lf 1761367) (lf 1761367)) (node (lf 3195179) (lf 1044931877552980016) (lf 3195179) (lf 3195179))) (node (node (lf 10537361557) (lf 136352328024092) (lf 10537361557) (lf 10537361557)) (node (lf 1432179319744348190) (lf 1053958868151468104) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6376005665) (lf 8560027921910960783380) (lf 6376005665) (lf 6376005665)) (lf 3539285))) (node (node (node (lf 1122439) (lf 963864887586111532) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1116992775226048564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 7231790284410349322248) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503516619794991923246) (lf 6125057710773940551712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 116561118134283) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 136352328237110) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7969876220142187741192) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 765703199876530214) (lf 3260681) (lf 3260681))) (node (node (lf 12282224791) (lf 136354072715354) (lf 12282224791) (lf 12282224791)) (node (lf 31339772698647) (lf 126456722931784) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 747674507715854348) (lf 118211661586583) (lf 118211661586583)) (node (lf 3359031) (lf 909834881834975288) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 16106946632) (lf 12953575601) (lf 12953575601)) (node (lf 1053968771877191842) (lf 8191048005539336503318) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 864779649745649808) (lf 7822230229749414133804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505150531) (lf 1117010369559838804) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 7305793441184017317910) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217674757) (lf 981883680853491723) (lf 42334217674757) (lf 42334217674757)) (node (lf 7046897673) (lf 1035926877187407924) (lf 7046897673) (lf 7046897673)) (node (lf 129206375243971) (lf 6493992579054663139336) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7674638256168252833928) (lf 116553870278667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227842879504) (lf 1117010367546572854) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 7453340380972290916390) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1080958479038251036) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 1053959973434638422) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 8781532961585907662860) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342661) (lf 1071975465952673848) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 117656804573195) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 954868685662224428) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 1053959967663226966) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803303) (lf 6272631660065350516762) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046286980775231620) (lf 954863185889493046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 1080981570393391156) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 7969741112153366380552) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15168323762) (lf 7305703376888051138596) (lf 15168323762) (lf 15168323762))) (node (node (lf 29139004465171) (lf 1035940073541779532) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 918836583665827898) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 7231799293808627335180) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211553) (lf 909820588183715882) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 837755297430192156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532061) (lf 954875276826345544) (lf 1532061) (lf 1532061)) (node (lf 6376054863) (lf 7674539170375017906196) (lf 6376054863) (lf 6376054863)) (node (lf 3440973) (lf 8560262142076933308496) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 963856091493089308) (lf 13221568645) (lf 13221568645)) (node (lf 3691307043) (lf 1117012565898772524) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964805) (lf 5682227753418909384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139978) (lf 8191120065332397817882) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695889) (lf 981886979388424203) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 7822257256844736544822) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 882780298319167496) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847))) (node (node (lf 14295670933) (lf 136353669611531) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112869908) (lf 1053944574500438074) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 47834326425623) (lf 7231844329804901122060) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326251) (lf 7674728336952530599984) (lf 3326251) (lf 3326251))) (node (node (lf 10805813389) (lf 981870486714122268) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372703) (lf 117654455763016) (lf 106115691372703) (lf 106115691372703)) (node (lf 663585) (lf 792714902036152340) (lf 663585) (lf 663585)) (lf 3473751))) (node (node (node (lf 1122313) (lf 1035922481624170540) (lf 1122313) (lf 1122313)) (node (lf 7046750245) (lf 1116994974249336884) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852041) (lf 7231799291609604079624) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090799) (lf 7453223284083444187168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 117660629778443) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 981884780365283382) (lf 7449468971) (lf 7449468971)) (node (lf 44535523156041) (lf 7674737322161552801800) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244301) (lf 7010555472807673069606) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 16107266148) (lf 10805764245) (lf 10805764245)) (node (lf 93696104703966975552176150) (lf 954875284074168396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 765688906225369100) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3359035) (lf 1071964470836232248) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 8486466129995403804700) (lf 12819112095) (lf 12819112095)) (node (lf 106115624206496) (lf 136354877718600) (lf 106115624206496) (lf 106115624206496)) (node (lf 13134550210374361710628) (lf 738672806019235862) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1080962878158569516) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1053958868151599188) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 1053941277911760948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8633995059783214399540) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 7453223270889304653832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1085498367650955440) (lf 7305658340891777351716) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812127763) (lf 119852807815179) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 131953609965622) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 7010429357724455305228) (lf 14430150867) (lf 14430150867)) (node (lf 3326231) (lf 7674728331454972461094) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 810733701544968220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325099) (lf 1035947773948379226) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 6124994653782087483412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260743) (lf 7969885260326791331908) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 810733698323546123) (lf 872488965) (lf 872488965)) (node (lf 3557138469) (lf 1053947877464555564) (lf 3557138469) (lf 3557138469)) (node (lf 56630687899719) (lf 136355549724758) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644907238) (lf 8191093043734633545754) (lf 16644907238) (lf 16644907238))) (node (node (lf 647185) (lf 100064618643510) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 1117012566435643444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 765686707202113544) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712007896) (lf 8781442902787499622436) (lf 16712007896) (lf 16712007896))) (node (node (lf 46732801187861) (lf 963886877550231636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 102261292859450) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 6272586616372495335436) (lf 119311307530437) (lf 119311307530437)) (node (lf 3359011) (lf 7674728333653995716650) (lf 3359011) (lf 3359011))) (node (node (lf 15944730714125) (lf 918839887569453084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482925) (lf 1035940071326974024) (lf 1482925) (lf 1482925)) (node (lf 14967070927) (lf 7231844334202947633172) (lf 14967070927) (lf 14967070927)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 819749699509993516) (lf 11074183301) (lf 11074183301)) (node (lf 6912663591) (lf 864791196093300788) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874311) (lf 6493884492663606050824) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071985919098699946) (lf 909811792090693658) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302663) (lf 1035930178205564986) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 918839889314283574) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 972852292208754696) (lf 7449862223) (lf 7449862223)) (node (lf 3285391) (lf 8191264186018032074788) (lf 3285391) (lf 3285391))) (node (node (lf 47830836371475) (lf 117656804687958) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170901) (lf 1117019163908161594) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522861) (lf 8191264192615101841456) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 136349911416860) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 136353803845704) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 936830091722686484) (lf 7181492323) (lf 7181492323)) (lf 3342681))) (node (node (node (lf 79174032212100) (lf 136350985707564) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825524745) (lf 963875885453852724) (lf 3825524745) (lf 3825524745)) (node (lf 99135754527523827993837576) (lf 5903651732698609958920) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175194287) (lf 7453232291282698944544) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 12886040676) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 136351656247350) (lf 11879702699) (lf 11879702699)) (node (lf 5436416017) (lf 8191264170624869285896) (lf 5436416017) (lf 5436416017)) (node (lf 3162383) (lf 7969786164642314584102) (lf 3162383) (lf 3162383))) (node (node (lf 14563942551) (lf 1053968763756265483) (lf 14563942551) (lf 14563942551)) (node (lf 105015642742935) (lf 1053954475876499532) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 8781415867995595816972) (lf 5973401685) (lf 5973401685)) (node (lf 3522875) (lf 999907975236206648) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 1035913683048103964) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8043735291414593568844) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 7674584207470803320854) (lf 65428391796839) (lf 65428391796839)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 2214846493) (lf 1117019161894895644) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 1117012568046256204) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 7674638250666331865110) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 98965106786356) (lf 614411) (lf 614411)) (node (lf 7046832165) (lf 131954281709620) (lf 7046832165) (lf 7046832165)) (node (lf 58829979623499) (lf 6051252706886319079432) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 891800691847659552) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940557) (lf 16107700235) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 8634031089679745056822) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 8781587002582412951560) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326223) (lf 891803990382542886) (lf 3326223) (lf 3326223))) (node (node (lf 14563942537) (lf 16644964487) (lf 14563942537) (lf 14563942537)) (node (lf 855784546461073558) (lf 1035944475413495892) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043093) (lf 909804095509299212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309887) (lf 1044946171204288568) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 819749696892747820) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1080992567657316436) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166769830) (lf 6272613645666841002010) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112710479093893) (lf 136351522578484) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 8634031088580233429044) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 6494001586253917896712) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 765702100364902436) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 128652189450312) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880044) (lf 105565599105082) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134467) (lf 7969660049559096819724) (lf 14430134467) (lf 14430134467)) (node (lf 3293467) (lf 7969903258232626429990) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820755) (lf 7527091322972686172188) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276715) (lf 16107700324) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244826) (lf 7453160227091591118868) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490121) (lf 8560226106682844512324) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 2483134469) (lf 2483134469)) (node (lf 98967590576290) (lf 1053936877918814252) (lf 98967590576290) (lf 98967590576290)) (node (lf 98531217821735768159698950) (lf 136354877718628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 7674593216869081333786) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 136351656763446) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968211596) (lf 7305703361494888349704) (lf 114362968211596) (lf 114362968211596)) (node (lf 1949918) (lf 936838887815708708) (lf 1949918) (lf 1949918))) (node (node (lf 12147925139) (lf 116557293060180) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1117004870256787514) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 7674539165976971395084) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3408169) (lf 909823886718599216) (lf 3408169) (lf 3408169))) (node (node (lf 88521223397525) (lf 1035933477881298972) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148527) (lf 981901273039798344) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376071249) (lf 6493992585651732906004) (lf 6376071249) (lf 6376071249)) (lf 3424597))) (node (node (node (lf 188423) (lf 954857688062918700) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 8486322028001467220020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 6051198663690790535176) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 7674728324857902694426) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 12886007880) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 1035933479626129462) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7674701293364533772296) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 8560289139485441769508) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 136353804279894) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772796951) (lf 117660629778504) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 7453223273088327909388) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 936853181466918968) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 7896161312436369653788) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 136354072313928) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 5903651740395191353366) (lf 15504007331) (lf 15504007331)) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 6715425585324827770924) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 136355549642828) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 1044917583901818902) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 954862082686615563) (lf 1663115) (lf 1663115)) (node (lf 3825606665) (lf 963869282075738164) (lf 3825606665) (lf 3825606665)) (node (lf 120410416455883) (lf 7453205256490795139080) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074449) (lf 7453340377673756033056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 112159514787912) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 963870382527004726) (lf 16040583343) (lf 16040583343)) (node (lf 131955422757008) (lf 5682263784414951669772) (lf 131955422757008) (lf 131955422757008)) (node (lf 3277077) (lf 999890383050047526) (lf 3277077) (lf 3277077))) (node (node (lf 118757323341960) (lf 7527046286976412385308) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576050203) (lf 981902379396579414) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221012) (lf 7453367388276404027404) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195205) (lf 1044949469739221048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 85771235328007) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1116994973712465964) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 8486484176279750525014) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274597) (lf 7453205266386399789082) (lf 7047274597) (lf 7047274597))) (node (node (lf 7526974222789667537028) (lf 100064886849590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218878664867) (lf 963869283015376948) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104516) (lf 7305658325498614562824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 7674611236765148987428) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 954875280517398604) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564863632) (lf 105565599334458) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8043744303020015894674) (lf 5682272791614206427148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490077) (lf 792726996664057898) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 8486322014807327686684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581243) (lf 131957100380266) (lf 1581243) (lf 1581243)) (node (lf 1826911) (lf 7231817312605183361044) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 7969930297422576746566) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 85770967253020) (lf 9463472261) (lf 9463472261)) (node (lf 98967590576260) (lf 1080980470344876076) (lf 98967590576260) (lf 98967590576260)) (node (lf 1035945575865442438) (lf 136355549855846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 7453250302382673575962) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 954865381221548043) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 136355549446196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 8560081958509419560968) (lf 6376005711) (lf 6376005711)) (node (lf 15973728446) (lf 7453340379872779288612) (lf 15973728446) (lf 15973728446))) (node (node (lf 14295474325) (lf 131955623518292) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 1117010367815008314) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 6125039685380314759180) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 1071953475719856176) (lf 3244331) (lf 3244331))) (node (node (lf 10537361549) (lf 918820090991411228) (lf 10537361549) (lf 10537361549)) (node (lf 11732412989545260630046) (lf 131955623100488) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 778273) (lf 747678905762365460) (lf 778273) (lf 778273)) (lf 3359063))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 1237127) (lf 1237127)) (node (lf 3288653861) (lf 864793395116589108) (lf 3288653861) (lf 3288653861)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090855) (lf 6493992592248802672672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 116561118584916) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 918834384642572342) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8191237149027105013768) (lf 16040714439) (lf 16040714439)) (node (lf 3326217) (lf 7231889380094826070054) (lf 3326217) (lf 3326217))) (node (node (lf 14429708439) (lf 126452897726564) (lf 14429708439) (lf 14429708439)) (node (lf 34638307581975) (lf 128655746220104) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 7231871351402665394188) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408183) (lf 936856480001851448) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 1080980469271134236) (lf 6375858207) (lf 6375858207)) (node (lf 12953575585) (lf 16643817544) (lf 12953575585) (lf 12953575585)) (node (lf 57731139018789) (lf 7453205264187376533526) (lf 57731139018789) (lf 57731139018789)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 981901273710936148) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 7453367393773962166294) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 98965107015732) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940896786848202788) (lf 1053941275965325364) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 129207314784459) (lf 738665109437841416) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507124957392) (lf 747687701855387684) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1204243) (lf 116557561364552) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 981884781036519478) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 6272559594774731063308) (lf 5704933443) (lf 5704933443)) (node (lf 3227927) (lf 7674701309857208188966) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 1116987276057215004) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 131955758202966) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 7674755338759085572108) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162439) (lf 8560172060188781084734) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 16644104203) (lf 1597603) (lf 1597603)) (node (lf 3557072931) (lf 963875884916981804) (lf 3557072931) (lf 3557072931)) (node (lf 1630279) (lf 131955757449302) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 6493992588950267789338) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 139275) (lf 963870384875814966) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 1117010367412355124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 8560036922513145774088) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 7453277329477995986980) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509587) (lf 1053954472319729740) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187619) (lf 954865381221662778) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522515988) (lf 7453160222693544607756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244321) (lf 936842186350592042) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 8486340029205837201436) (lf 1286173) (lf 1286173)) (node (lf 1581237) (lf 963882476215304264) (lf 1581237) (lf 1581237)) (node (lf 12913148743045081579550) (lf 6051252713483388846100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457357) (lf 8560289168072744091736) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 136349911056395) (lf 10000375941) (lf 10000375941)) (node (lf 6912532515) (lf 136350985388076) (lf 6912532515) (lf 6912532515)) (node (lf 57729259987013) (lf 5903588682303826657288) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 8560054946807259938842) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302667) (lf 102261292744715) (lf 1302667) (lf 1302667)) (node (lf 11611234469) (lf 837769592960401462) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 891787497708126216) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 7674737337554715590692) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 136353670062164) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 131953878401082) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 7305631306099873546252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375405) (lf 7674737344151785357360) (lf 3375405) (lf 3375405))) (node (node (lf 10537312397) (lf 85768618442780) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 1035945568885194824) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 882786895388934164) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 4899086345) (lf 131952939163692) (lf 4899086345) (lf 4899086345)) (node (lf 3825606695) (lf 105565196451892) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874249) (lf 7305586267904576503816) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194343) (lf 8560027928508030550048) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473609) (lf 117660630212694) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 100062269603894) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 7969885227341442498568) (lf 5436465229) (lf 5436465229)) (node (lf 3260685) (lf 7305703377987562766374) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 16643817483) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841255) (lf 963882483328925772) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962077846) (lf 7231889365801174908940) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3440955) (lf 909835981346619448) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 8634040082585348653084) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 131957099675720) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7010501420816051503126) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 87650737709102135901454371) (lf 1116991675177533484) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505150469) (lf 131955623231572) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 8191264178321450680342) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 1053941278180196404) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32438747504683) (lf 1117004869854134324) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456714) (lf 7674584199774221926408) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506722107568) (lf 7453232293481722200100) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10134659219) (lf 119856096297032) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 136351656476726) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7453376409769309945894) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957988797898440714) (lf 8486313007608072929308) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325083) (lf 1053962172457893978) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 6272568606372032331796) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 810733704162213916) (lf 1409359877) (lf 1409359877)) (node (lf 6778363941) (lf 131954281644076) (lf 6778363941) (lf 6778363941)) (node (lf 56630151012419) (lf 136354072395866) (lf 56630151012419) (lf 56630151012419)) (node (lf 136355549880550) (lf 8560027925209495666714) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 385035) (lf 100064887078966) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 1035926877187637300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260804) (lf 7453250292487068925960) (lf 114362968260804) (lf 114362968260804)) (node (lf 2040040) (lf 855774093315080228) (lf 2040040) (lf 2040040))) (node (node (lf 10182836931262867980292) (lf 963886874261880843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 1035930175722291258) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 693631312187310092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211559) (lf 8560172049193664806954) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 954868684588482588) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482909) (lf 1053954470104891464) (lf 1482909) (lf 1482909)) (node (lf 14967070879) (lf 7305631310497920057364) (lf 14967070879) (lf 14967070879)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199971) (lf 819754093060210740) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 630578718380752904) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 936833390257569818) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1053944576715079738) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 954868686333313078) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 999873890375630856) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 8560199067492894195748) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1035945571099918422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1117021362931449914) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 6272631652368769122316) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178801) (lf 8781560002974881234992) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 7822338307344378200092) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 119853479051336) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 1044916484390191124) (lf 6913024035) (lf 6913024035)) (lf 3359067))) (node (node (node (lf 1138699) (lf 819754097288069172) (lf 1138699) (lf 1138699)) (node (lf 7046897703) (lf 981890283963367476) (lf 7046897703) (lf 7046897703)) (node (lf 99135754527527676485877768) (lf 6051225685288554807304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943847) (lf 7674593220167616217120) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 126456723202150) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1117004869988352054) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 8560199052099731406856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211535) (lf 8560081975002093977638) (lf 3211535) (lf 3211535))) (node (node (lf 14563860617) (lf 131956831207435) (lf 14563860617) (lf 14563860617)) (node (lf 104465887019174) (lf 136353133625420) (lf 104465887019174) (lf 104465887019174)) (node (lf 48934106603593) (lf 792710503989641228) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162431) (lf 1044943972181000248) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 1053928081826021404) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8486457149184428113996) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 747680005273993238) (lf 61029942616135) (lf 61029942616135)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 1297054836638056464) (lf 1080992563899219996) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161600707) (lf 1035940071327170636) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 891795194289520662) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 98960878764043) (lf 1155211) (lf 1155211)) (node (lf 3825508361) (lf 136352328220724) (lf 3825508361) (lf 3825508361)) (node (lf 99739700883462732043010058) (lf 6125039683181291503624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 909815090625576992) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 16644571271) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1080980471015964726) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 8560262102494514708488) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178773) (lf 909818389160460326) (lf 3178773) (lf 3178773))) (node (node (lf 87970997764232) (lf 16644964491) (lf 87970997764232) (lf 87970997764232)) (node (lf 3825655861) (lf 1053958873923010644) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 936825693676175372) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1071967769371164728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1116992774689177644) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1117021364676280404) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 720660606532976666) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552835717) (lf 837769595577647158) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 1080980470881746996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 747672308692598792) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7231889378995314442276) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 16107233352) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 954868686601748538) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 8191020978444014092300) (lf 14430134419) (lf 14430134419)) (node (lf 3326235) (lf 8560199068592405823526) (lf 3326235) (lf 3326235))) (node (node (lf 120409073901723) (lf 7822239228152575868956) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 16644571236) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 6051225691885624573972) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162443) (lf 8560262135479863541828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 131952938647596) (lf 94569074278532) (lf 94569074278532)) (node (lf 963883583311200390) (lf 136355146186852) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 8191102050933888303130) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 136351656796214) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1117019163505508404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7453277314084833198088) (lf 1695823) (lf 1695823)) (node (lf 1949886) (lf 999889283538419748) (lf 1949886) (lf 1949886))) (node (node (lf 14295408787) (lf 116557561495636) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 1080980471284400186) (lf 12550824099) (lf 12550824099)) (node (lf 117112082825364) (lf 8191048000041778364428) (lf 117112082825364) (lf 117112082825364)) (node (lf 3457321) (lf 936845484885475376) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 1053947876390813724) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 116554944118856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376071201) (lf 738671706507608084) (lf 6376071201) (lf 6376071201)) (lf 3473749))) (node (node (node (lf 319495) (lf 954857684640038923) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 8633895980591412068404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 6493920521460625080328) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648378493627121710) (lf 8560172040397571784730) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7600842271574581133446) (lf 12886040648) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 1053947878135644214) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7305793433487435923464) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 8781695104366632828964) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 119853479051275) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 119859653066824) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 7674584201973245181964) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506485) (lf 1044939574134423608) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 126450683117640) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 6272586621870053474326) (lf 15772442819) (lf 15772442819)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 864790096044785708) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 8486466160781729382484) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 7453340372176197894166) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 7046897713) (lf 981883680853655604) (lf 7046897713) (lf 7046897713)) (node (lf 129206509478091) (lf 6125057697579801018376) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192074417) (lf 7674755349754201849888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 116553870278663) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 8486466144289054965814) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 5903624713299868942348) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 1044926379994841126) (lf 3326229) (lf 3326229))) (node (node (lf 118757994446984) (lf 7822194192156302082076) (lf 118757994446984) (lf 118757994446984)) (node (lf 32439015923739) (lf 117660629893206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 7674728317161321299980) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 1071971067906097208) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 105564659580972) (lf 15235113123) (lf 15235113123)) (node (lf 116561454579844) (lf 1080983771698380886) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274569) (lf 7674566195271317061658) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 954863185621057590) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 8486466143189543338036) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 7453232278088559411208) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 8560054952304818077732) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 963882479772155980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1035933479894564922) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 5903633720499123699724) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 7453277332776530870314) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 1080963976596471836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532085) (lf 136355146891370) (lf 1532085) (lf 1532085)) (node (lf 6376087639) (lf 7305604288900155785236) (lf 6376087639) (lf 6376087639)) (node (lf 3342667) (lf 8560226107782356140102) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 85771235688476) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1117009267363840044) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 136355549888618) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 7674611231267590848538) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302673) (lf 954865384912748602) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 837769591081353270) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8781442887394336833544) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 7305793448880598712356) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 131955623551060) (lf 12147925125) (lf 12147925125)) (node (lf 31339638464533) (lf 981886980059775034) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 6272613637970259607564) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260715) (lf 7453340386469849055280) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 954848888547246108) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 136353669611592) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973352481) (lf 7453232284685629177876) (lf 5973352481) (lf 5973352481)) (lf 3408215))) (node (node (node (lf 1368199) (lf 94567328940076) (lf 1368199) (lf 1368199)) (node (lf 3825524773) (lf 837768491569725492) (lf 3825524773) (lf 3825524773)) (node (lf 57729259970569) (lf 7453151213295266594824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 738678303577374752) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288473613) (lf 117660629778439) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 954863182198407222) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8560172030501967134728) (lf 16040845519) (lf 16040845519)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 126450683117579) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 16107700296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176198) (lf 7453232280287582666764) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3424567) (lf 972885277557686328) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 8043744272225569259548) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1053968763756265544) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603338648727339076) (lf 7674566193072293806102) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8486313016404165951532) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1080983771564163156) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 7674728322658879438870) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 98962757812235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940896786177097736) (lf 131953475518516) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 129207314768067) (lf 7231862342004387381256) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124957360) (lf 7010510435711887654948) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1543675923) (lf 117656804573256) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1117012566569861174) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 7305793449980110340134) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 864790094971043868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 136353804714070) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 5682272796012252938260) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211591) (lf 7674755366246876266558) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 105564659810348) (lf 6778298403) (lf 6778298403)) (node (lf 47833655337027) (lf 136353803960406) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355549880550) (lf 738675005042491418) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 253969) (lf 963870385144250422) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 981883681524891700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 8781397851398063046664) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7674638258362913259556) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465157) (lf 131955086680140) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 963872580610621498) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 6051225687487578062860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277089) (lf 972870983906426922) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1116994972638724124) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581229) (lf 981896874993221704) (lf 1581229) (lf 1581229)) (node (lf 14967070935) (lf 6125039689778361270292) (lf 14967070935) (lf 14967070935)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 136349911965724) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 1117019162968637484) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 6051162634893771505672) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 8781415875692177211418) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 102263910334522) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 1080966177364590646) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 909801896486043656) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 8560181053094384680996) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 981902372551442443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 136351924912186) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 65426780905495) (lf 7453205258689818394636) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440941) (lf 7674755358550294872112) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 1035913683047874588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575599) (lf 1053959967663112264) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 891794094777892884) (lf 6913040483) (lf 6913040483)) (lf 3178841))) (node (node (node (lf 9740205138888510980100) (lf 131952939196460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288653833) (lf 918839889180065844) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 7453160220494521352200) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 6494001599448057430048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 119859653468250) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1035927976699035702) (lf 7449468967) (lf 7449468967)) (node (lf 5436465225) (lf 8560181037701221892104) (lf 5436465225) (lf 5436465225)) (node (lf 3293453) (lf 7453277330577507614758) (lf 3293453) (lf 3293453))) (node (node (lf 14563860629) (lf 16644137060) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841239) (lf 112163071754316) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 7453250294686092181516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3473723) (lf 936857579513495608) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 1080981568782778396) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 136355146186824) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 7231862349700968775702) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 864791195556429868) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 136353669742676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 8191291199919214952470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 131953475354635) (lf 112709673787525) (lf 112709673787525)) (node (lf 58827026571307) (lf 7896161325630509187124) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058123378647646346) (lf 8560027915313891016712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 7674593222366639472676) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 9060515912) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1117019163639726134) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 7305577262904345001996) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 7674737338654227218470) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 1116991674103791644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 136354073149530) (lf 12550824107) (lf 12550824107)) (node (lf 122610245001371) (lf 6493929535256949604372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 7674755369545411149892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 819740903148535836) (lf 2483101701) (lf 2483101701)) (node (lf 6778429477) (lf 136352328155180) (lf 6778429477) (lf 6778429477)) (node (lf 98530627489893313900199942) (lf 8634112174264247173210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644964585) (lf 6272640667264605274138) (lf 16644964585) (lf 16644964585))) (node (node (lf 647179) (lf 1053942377691824182) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 1053941275965554740) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 7674611221371986198536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040024) (lf 882795691481956388) (lf 2040024) (lf 2040024))) (node (node (lf 10182981046450943836164) (lf 963886877818667092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1053944574500208698) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 7231817308207136849932) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7674755355251759988778) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 963875883843239964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1417373) (lf 131955086164040) (lf 1417373) (lf 1417373)) (node (lf 14967038159) (lf 7453205263087864905748) (lf 14967038159) (lf 14967038159)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 94567060275244) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 7822239241346715402292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 7453115184498247565320) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833871) (lf 999883785980280858) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695879) (lf 131953878720570) (lf 1695879) (lf 1695879)) (node (lf 11879686285) (lf 963875885588070454) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 1044909887320424456) (lf 14027448519) (lf 14027448519)) (node (lf 3326211) (lf 8781559996377811468324) (lf 3326211) (lf 3326211))) (node (node (lf 10256777031044682629126) (lf 131955757736022) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148056213) (lf 136355549495354) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 738667308461096972) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375413) (lf 8781695110963702595632) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 7896125283639350624284) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 1035947767908483144) (lf 12819325111) (lf 12819325111)) (node (lf 7181459491) (lf 1071938082557067284) (lf 7181459491) (lf 7181459491)) (lf 3440987))) (node (node (node (lf 106507) (lf 837768496066019380) (lf 106507) (lf 106507)) (node (lf 7046750217) (lf 105565196681268) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485861384) (lf 693629113164054536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407411994831) (lf 7453250305681208459296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 126456722931723) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 7896161326730020814902) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 8781559980984648679432) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244303) (lf 8781442903887011250214) (lf 3244303) (lf 3244303))) (node (node (lf 10805747849) (lf 136354878021734) (lf 10805747849) (lf 10805747849)) (node (lf 104465887019158) (lf 963886881375436884) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973401673) (lf 8560081960708442816524) (lf 5973401673) (lf 5973401673)) (node (lf 3211583) (lf 1071965570347876408) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 131951865135132) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1117009269511323724) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7453232285785140805654) (lf 57731273252903) (lf 57731273252903)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p35592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e13a8e5aa24309d470450bb83ca019c1b690baa23b44748908ef71dde32bc7218dff222e448a892c34d0485448e0f2806305d642ec38a88210f024352890d12122460bd404081e522524494797444f80e2113a894c38d04360aac893c74b104e1dfc1e6512584ee32f2891cc8104ee396285bc72305551b2e33786ca8e4742dc391512186da380c13b8c76a23f043c28347858fd21e12663c275198d44767898f4f04ee338a39fc73f10421e02663c27b198d446e7a2911984ee335a88bd1171bfe0da4783511786da0d9c70447af8f0e1eba88ac6ef0e3b209438e511380fe03bc1638045012d057608b815ca22302240fd9102a21f07c4073510d843e091a850d0a105553f0e0458fc2a21713ac3134701809a01ea064c7010191432e03390caa2130424883c027004201ea882c11109be039a881c1112203138407350ffa11e026a386c80d0e1943f6041909aa1bf1e5437246e180c6021437090e2a1b341cc3cb48178c0a1e6640b87fa8dff0fec86c46fb81921bfc41087990df62094372845d21be439287dc11121f11ea641387a8a1f3022c17d80e6893b023424e50f7863e039a879c06321e541de064907702bd43d606486fb0dfe209441086e50f3243ce03b8009087d128604684a0a1e301bc17e80e6a1db079404090eca1df018c86f50ed82360db484d50eb8556004c0cb50e981a60caa873c03b0135438e264806307f6438a872c06321c7117422047b98f7213f2870c50101cd437e00480768e0b1c1406450dd80c6057a86dc16b06fd4366321848a90531bec06448179052205c35550d78d260caa86ac38d078d434e031804108de01da3c1c80d0f05434616e90cf8d260c9a866c2bf0645432e08d81e301060e341b681972176432683c8720a0db0064064906d0da1431e3f48750a0e3022c838478f90421e3a3cfc7870f3d4316347832aa11f423c06446fd8dfa0322837c38d019241bc0cb50c3807a018c07981b700ee1c2409e50c182060c8a85fc06301d6025c03b90bd8dd21bca85dc11b02b942e628b85af0b2941660379058a16f20343a750b58f7e1e1c37c50b38ea21fa437b50b182060b741915095810e040c16e9094a15f0bf413147478eca204c3a3505985fa4162856d0790e991c0e38180c88f8720a43e150ab86660d4a854c3330725429e1998350a0bb040482e47098e12209c37350a589c6039a851c0ff211942661999098a1430324836874a8e9320943a4509f8436180c12f509d90421cfa374c8210dd1426e03280c920ee059284cc351206a0e4a3b9c82b0ee51bc641386f0a12f17c47f5c6ab1fd61fb284ac0570155424e413874aa123076c0dc80c90132423e37d88250ddd4236043804d01551b863cf80c90dc21c12845c6ff019142264108798a10f0fec2aa8444a10b019436d508380a23f52840c06502b941fe046907d89ba039a83dd07701911b6e36d80c8a0f3208438a50778e2a208437f46db8db61c0282ec087039e4172388c8250e211b4e03286d2a0bf032482f86e48e2f203439146db8db61c5c0ae507583c60572839c8270e3d41c611082bc8f2b20943ca506f8e3e41b641386fca0d7131c834c20720cf032482f8730835f02240d746d7819e0c8a369c11b01921bf437f86d30dae1c7c38a81990b5e057a3a0c717101a1d02832c711104a1b92831c207027a1ccc830c8270e113fae4158814849b022c1264743811a3faa36ec6dd0e85093618282b8848b0914010824c8367022409281b2a0bf209437d505d80aa02aa82dc06f0612416610f8262a0af01bc184821f04c9415601180350485414e0298fcca0a302240d9504f8cea1b1a826c16f06860dfa81ad0350ee5412e2c286bea09308a411586b2a08f05bc1c0504581421312821c195037d1d864148760a083043c109503f8d6a10ec2ac503d844600da81dc057048d1dae415876aa073146c2c39037829a150a81ac82b0ebd40ce2898534a0630cc412d836e90332064355502f8a021a623eec72b0f8b208c3e246e38dc61f742c9502d8b2a40ae1c990298fc61fac3bc50278f82409641587dc8d7718cc35d5023821a0c8a810c595203f1aac3ef8823103140762ac901b8f821f3641587cca033404c35950178e561d8e4118762a02b0c8418c80e6a02700c401985eaa02308bc18382b6a01f0c1415a500d86060ada286c4950979140e28180d30a19402e2be90098a2214ca803c01f006610aa802c22105aa0ad2801c56d0ace04ba7e9c4051fa5400604684e5080a12827ffcfff1a02116c67a4fff9ff6340c22f8cf29ffb13ac0ff856d0b851df6412877c9ff711c422c8cf69ff315cc7f140018012001400084cb08b2154421f815f1fef1e6c7fac80d0e2d3fce2248ff18c1e1aca7f7c0d901be00da111c223044a1aca7f6c07109ca111a7f5c4e709413fa634a869d06023f9e27780e69fcb13847f1c1f50b853f8601984010806055c1ae86b29fbf033406d82129fbb28fc1d88b309fb713842854fd981c2084a7ebc06b021201ea7eac06b00f53f4e04684e509313f2604683ff1f913f4603883fd08913f3e26f850a9f9b01ac085807a9f9701ac26f84489f9312d426e84989f8f137c2234fc58ad215740c54fc3860e0ae27e0c22705691fbe41487ee9f7f04b40d64fbd8a3e148401b4fbb8b5e3ee628b85929f6f15fc27c843b08f1) (ReplayFast.packedGroup 6 0x44847ab8f5b01f6076c0408067211641e48bf85cf1c0605f47ac4f5b899a133c7ad86c31eb946063a88ef71e8a041c13790831d690d3e024834f027944a629f911b880610ba3a8c751223644a28bfc36b20e945f68908eaaa2f70ddc3594fe7861a3f9a8b7c097027a448e38586f2a2371d44891875104360ba48b782c3054e1d3c39b80ef2236076c8bcc1b9040d45de0bc8de8a2df1d448b782751b0945d60ba90eaa2df1d44896827722dd45ce1fe856122e313ac223516f84ea335a8b6c71d0331441688286eaa1bb0b1486e516b894614128b4d15502794396374870b20f2439403b50b3807603ac859516786660e428b2c4ab01311d4672187511ddd458e0af874104bd45860af8ff50db1457e25d915d89be141285fc2070e6242fc3d3515b87fa10aa8acc0350859455e1118246a133426409e51558e221c1a8a9c55502c91ee63d387b8a2a31dec355514f8a6204fa8a6c4eb1fa116ce2d985b12193057c8648198a293152c2e1511b8ea209d48a48e8704ea086c8a6817f223545361738d851bb20b0c07781bb008642ca8a5d1211ac9452613b9149225a32328a4c10104ea1c0488d4723832e1c8c15551478446092a8a2c4ed1fa1450e0808212a2830fa418686c4a27f0fdc220513b98be42dc89d8c6ea27b010c0dd8096a277010c04b513980ae0404170912b83a602aa85fc4cd099e33ec3618cfe8ea342fc73d912b0ea11f563ea8814a2573c1c1408e9d00a203e40ed82e7225635bc0dc82070e661bc484982c3012e001c15351378dea441639b8206a1ff0ff421650ed820a12ec0574f1d88e611747928f1d0a7e439e1fe842ea1bb011410c90b3812e42cc15350bfa17e35bc16180ef21ba1d42872c13f0afa057a86ec17f1b9e06ec08c8043012e1bcc38590791e0e05e46ff90c3a0ea0e1c09e44038806100435950bfa25a1d4284fc1f3042542460da8212a11b199c794508783763fea7ffc10f0a093fee08c88268da7079c3694ff380fe43fa7f0c0ed212120ae0388ff2905301747f046e189a21b82413c2f121191bfe04286fe904b0bd4876482380d2427a410c4d3210d207e08c90c2903b01fc85f481b8c523ffa0aec1dd02b91c06035870080f701c403d481980e24412409c1dd21b9204626590e4901f01fc873480d88e63fea03bc06300ed065e0408196813701fc04d409d80fe0272153c083054d06660408198833f02040cf444180d2110204bc07f012d12260428488887f01a421f444580d21112221c0690885066e040819a84bf019c12f416580ca05920afc06502bd0586032816082c701940b14487810a121a04cc07f01310aae04182aa8917021424542a981060aa20cec08103391ff641188188fe3208c3fe47d190461f423b7c8230edd1fae41187f08dab208436a470b90421c2a3d3c82510511b3e41286ce8f1320943d3477b8f121dea3b4c7890ed11d6e3c4875a8e5f1e2439747e38fd61f8a3eac7eb0fa91f263f587c88f6f1fac3db47a58fd61e92396c7eb0e59201640988048fff204c3ff47b590261ed23d1c8130f451fce40987f28dbf20ac36f421d90560872400c82b10011fe641587f88f0f1e1c40847db8f0e1f6a3dfc7870f7d1e4e3c387928fd31fa440747e7901a1f9a3ecc80d0fb11cde40687368da3209c368478d904e1e32355c81f0d55205640e86aa8e77206c35546df902a1aaa10ec73b0439006636f80188db31b6400c46d58daa0062368c6d100311b3e3678018a26b0e340f282f1078d41d608d806520e944660ed9118a15f01bc857501181164042806c08b2019403e045900ea00b022c802513380be3f527e3c0711f8d44be0878fda8933023424c40b3810e02ca057c087015d098e03782628937023424d449f811a127a135c06f04d5099e037826684cb01bc132426980de09a215ec08b05790ad604582b4856f022c15b42b981160ae27e0c08b1f810aee04582ba889301c4224417180da05c2056c087015902ae04380aa8163021c0584fbf81123efa0d6c089035906ae04481aa836302240d8444b80e2112a226c0710899111e03884469fdb10147f6512580a23f5a890c10b21053d3e18690a48e971d2c7a7511d857e449285bcc6f0376317a3a5c74b216e3bdc6638f44a233020408c81b7032d43562f380368eb3204c3ac50b78e9642dc6639118a16f1d2c3a8ccaf051a3c1a3a5c7511cb23bdc79782f50102086c1c682ab0e96209c3bf81e51e8a0d9c86a4751a23a1d448948179216d43ae87581b9036e3482875cd57037636fa85bd12304360bac85b908d023209d40ba8dd8a16f09d40ba8e87036e3762846c08303ca0e3485b81968ea30bac7778e43010607941c681791cf603e48468d6f058606e415487510fd21bdc3929134a11b03e41c681e505d603fc89082bf211a06d438fc20701061cdc399880d104e1d3c38f90eaa2430bac1c680f903ca020c154874b104e1ccc0ba8207036e373a88ed11d22423d3e789912f1e9d44c68418ecc9bc305fc6f0512f84ea3d8a890d1211cb23bdc7978e0301020e3417a821b22614486896912f225244cc8905135812e00140cb5133a246086c04182eb071a44c615587158e9a208438a90baa25f0bac7778e431bfe35bc04181e5071a046c16182a90ea21fa43928197037206ec73d817f1b9d44b6026912b81fe3f52894c2751e65)) (q (ReplayFast.packedGroup 6 0x46c17780831db616cc36947399bd238b403587391cc700747ea473989e60bfc177808300ce039c26387a70e621ce41038dec9c5b023c67d90ea9bd305e41f782ff05de086c0bf8323057e0a9c3a690c720f21bdc89e8db19b4a45fc6ec4d658cde195a405c7011b0a09bc8928d648e730bbc041806701ce131c845907922fe3a1c83580e689e7076c0f18dec869f07cc1f782ff05de086c0f1811b0e460e2c1f4836320ea1c4c1919093057e0a9a0cdc0bb05de086c04180670e96066c0848103021a04446408ce3191a317c6ff8cf9071a06e439182ab213e001484986ef09e61bf20cdc0bb05de1d2c0cd8e6319020d3c71681df1016350c7348de90e7206f40ba8db09cd3202c6a1834f1c5a077c033836d19f636c40de815d0e22383e398820699f7013c7ea480b869e38b40ef82ef101606d439cce5b06ce081c39c85b18f0a0f2a21ec5b1224a38e21a7ccfb087a45dc0268e5b06ce073c6d881b505de086c0f4811721021c4c8309093069e0a9c71c82bf015e37868999121097933ee405843d9a8645dc1b681e9087a05fc6d8443d85de086c04180670086045c84087130e323fd436886dd01920fd412f84c7087a17e42248e689017425471c85b184de396a0cdc0bb05de1d2c0cd85b119f63784671880b1919378617790dd1bc244947664de18436421c8658f2699f7023c177821b037243ac6468e8d071a0aac3a69079217605d46f645b184361c542d88ce3210e432c79245b185de43742d8913099e30c0434783268b63086c84390cb0b611c5604782ef043606ec38a8ce3216e0e34155874d20f242ec0b98c768e2b3784177821b071a0aac3a69079217616c60bc817f1b49066e05d82ef0436020c033874b0e2a3c8c6ff8e0f19c6317c1c690cb010e0aac63b874f212601b438b86fd0336131c2c785b119f607fc7fe80e719e20c0426c8cfe9e4f3c9c0ba908d1b7d3c9e8468dec9e471c5405d821b1e46338c41390cb02323c9663b817318dd3c8e38a8e0f8176086c3808d8b104e432c08c8d3502ea34826e7d07902f2383a3bfc21b104e432c08c81791b491c563a580bb0efe1c5462f82df1b9d3bbe1c683c88eff1dfc0da80bb05de086c04180671dde338c62f838d03ca021c155874d212641e437e90bb098e31dc78ec06d221d3bbe05d82ef04361d2c7778d8b071a0aac3a69079217605e469a4eef85de086c84a90a3057e0a9c3a6907902f239ee70790bb1bf209bc7044e0f9c1e45fc7b1477f836a02ec3a5877f0e2a317c84a87508e2b0bbc10d87010e2a362a6ffc1e503b63a3238ad0eb071a05d415587151a69373e0da90a30156323402a81b718dd1dfe3a58fd905de086c18a877f1b1636141c681e506ce449c155477fa12a428c3a8cc9b04de335a38fd10500ed13d6309844889e713d404c40bb9dde1d2c72180bb195e3d6c6b7871f0efe39ec0ed875105fe03ac01d80630102081c78387350e661cdc14982870dd21bc48398f271d3a01dc04b8099057e13cc06482f3053a3ca488c868f1b9e0c9c78e81111e4513ce25184c709e63c8c08886930a0d1dfe3a58e431dde02ec6578f5b1ade1c7c3a882ff01d600ec08683ef219a1dfc06182f31e523c9437286e70e3a1bc404b829d032e046c0b98dfe8eff1d2c77780bb1eb635bc3bf871ea19b0fbc0868e43195e1d4417f80eb0076373c08c877f01860bcc794911d1e4b01dc195868f0d223c9c23a8f228eff390c65783ef021a1d4417f80eb007643343a880eb03e60fbc08682ff00760c8c15f80970de61bbc83c874905520e2c1f4836320ea3c1c6ff877f02f63c9288ec6e50dce1c743788197053a025a866c6e70de2433404b4751836a06e473d810d0ea13c4e179908a8eff01dc149847306564604793471f817632bc7ad8d6f01d63bbc7218f1305e20e343bf911d0e3e39ea8c2c0e50a09447605d8caf1dde3c4c1788f5b1ade03ac3bf90dd1d3a00ec721909f0dca01dc3778099012e0afc88e8dcf1e3a3c8c25181e500c602043a59189098e03243c19184a31304342824f1d80b611a478e8f18a23b427c3838119210e04f409f8215069a1054121805f1e311dfe05d8caf1eb6447474e8e431ade06ec6e7805b037239ec7778f13071a0bc48c2877f21260aac1548215057e091a8c2d13502e6445a8c1c3010d8d3d6e05d8caf0e96460c17f911d1eb63a728c1ce431dde461473d8f13230602ec65780f32119461e349850aa30b074c8c251838e9602ec65781b52305461605d8caf0e96460e84a8e9d223b0a1c78350c384020fa284fc38d05e21c743a48f2f00260aaa797c38d03ca065a3a8c3ef213d02ee3a58eef0ea235bc72180bb1cf6076c0dc8f2f01da01141629137012d4236178880b871a1c7a05dcd6f02123bbc0bf8dcf008606ec783911d1e260bfc1f7832306560afc0bc8dff21861bcc4058097017202ec0788f230d224232861c1190e1641e486151818d263c8a88ec1bb00860464178838d03ca421c0cb821504321c843928e9d0e16431c028813d223a0aa23a8c7510e953d7617f820122053d6e1f590b09eb308047f34f578bc2196238fc1db0e3d3d3e1fb843e8ce319c40734f2fa24a3a723a8c1090e011d2e3a88ef71e8a1d2c663411d823a05c2741c05f0855380e0fe806d1e9d1d2e3a88ef71e5e0bbc7a28e590e964604741826f1d6a) (q (ReplayFast.packedGroup 6 0x2262704c3b711fd37fe28985989bf3021c08080e69bc3007c1214dcf87fa111a3ccc7990c0d372602c80ac9b7f07d408791009b6301942aa88211fee05926cac7110ddd362e0de80969aaf17843294d3585d61c0c3c283c699fb03bc25480471fe533e602084570882338e86f8076997b01340564c8d86021a44271868a98ef148c2d14c6f83ee04940d54c5f8b3a3efa413c3692101202e095833b03551dfe084875180a63f523a7c1e906da42023a5c1710ac60642391c3fd0ada45c238ac1ab035e04b42d146f78bd24352208c5eb0d650d3e20484070d65066e04182f120dd02ee04182f1071a428205ac74b0176066c05a8411197a03cc0758e7f1aee09c41a78eaa882302d40cd80e9082239fc07687011aed1b4e8a88390882302ec0cd80b5082235dc0788f3f1e6609bc8be4411817602d4799826f22723aaa05ac0bb016a202c0cd80b501d602ec208827b1b0910460cd80b501e602ec3a5841104e209ec743905d05ba3b0a208c19b016a03dc07980bb0e961044138827f04f63a1c17f83ef0da642c43998edc887b100c2154411816a02ec10d819b016e02e43a5827104f63d8c6ec8ec3071a046484a81b50e450d3e0e99094816b02ec3a5843d033602ec3a5871505fe02d43a7841102fe0d3a05ac2ff0e9e02d4208cc5f01e203b467c8c8d07de335c13e873319f902d605a834f869e10440768d8504de452a208ce8704de4484739434f869e03b407d8d94869f355c0788e8e816b05e41f782ff043602d405c80e900ce0c8c15f82a70e9a431c38590790dee36c408c875101e206ec021834f027e1b5404e8e1b0822414c70a47519a6a45fc6c2474f85fe03a43bf874f191a03ec67c8cd704de09f464d90d119f91d3e89c87508e731ff43ef85928e2b066c05d87150e721d3c6c5882718be03b4646474f8e2a02ec10d819b017231bc671838d05561d3c3c18dbf19ad31be02a80e91fa9209e10d80b9071a0aac3a7878302ea445c89a47398e2a02ec0cd80b902fe05cc63b47158176086c0cd80b90e961c5463787390efe209a6dfc3672269209e6df8119104e362e6c580ed1d1936fe6df80ed1a411dfe07487008e7302ec10d874b033603a405c871518de1dfc0bc8dc90e7203c47b18f9704de4484766477f843601343bf8f631b9e1d3415382bf015e09bc6f08ecc98df338c7fd8c6e8e73086c86587389b93362c8658d348e2b06d438a90eb212a37240db8e7304de3a1a6e4cdc904de376238ac1b50e2a37e46ff817918bd37fe84a81790ea137e610d8c771bf2086c84a90a3057e0a9c3a690791cf537e66c58df91a6931de10d8ce318ee37e61c690bb215a0aaa6f6c6790d8913d617f832289e70bfc08683ef0645066e279819b017609ec79944f38e96066c65e80bb1e6609bc8928eaa833702ec3a5819b09ea13ca399c11121ad13d640582ff05de086c27a81d903b609c413d87331d0e361408683ef06460afc84890b28e673b0c89c8e868da744e476c44f585de086c04180670e6609c413f827b1b0a3b0c7c2803b0da6034c08681111d0e3e040dc8cff21663dac15f805f048e00d427a8fe1094610b227ac4cf09963e1c27a8f748da70bfc04186d30e0603248638737054e0afc19183ef22f23a1a369c2ff0da60cac349868f1f02133c7c346d380760bfc1f78e87037242cc10382bf0e6a0c9c37486930da537a61fe85651f8d369603681fd01cd1cce17f827107d6040c177821b0106019c13f90b106460cac76e82bf0d261a3c1538ed90e663b7a279c19b09e602ec405c27b1cb513ce0cd80bb0e9613cc081810d0222202c13d8f6299ff00ec23484ab00ee320685e8098901737fc177821b0106019c1c682ab0e9a1d3c84986e90e2e1bf413d880b1e5e0014369c07709ee3e02279c19b017609ec27981e51ec513ce0cd80bb04f63d8c3a580bb033609c413f827b0da60bbc10d808300ce0e34155874d0e9e424c86386e90e2e1bf437b84c709e6202c797800500ee361404c84a309f214147c0480b9b0a06e474344f381760bbc10d838d05561d3483c90bb0e96066c138827f04f61b4c279817304f63822279c4f31b091ce669a90871b491b4e7b182ef0436020c033838d05561d343a790930dd21c5c39b86fd0e721b4c7978005023201dc4058c8103aa4252640c4c71dba13dc8c38ed89017081c6df46d3836a1b4a39cc1d30da7425476144f3a10e37620cdc0bb0e96066c279843d887a32022d9c6830d8913ce27981090206043462f8c8d0372076c084811119f2043464682ef0106019c85f44f385fe0bbc10d808300ce13cc3698c7700da07f466b8739191a076c137827d193633f44058c5f037216cc1034733a126133c37e45b381061ccc39890930b661e9a405c087212a039c0da906a8e7313cc10d82ef0da631dc66b82ff07de1ce419182bf054e431c37b817322751ce689c826f19351b4e17f82ef0436020c03381e319ae45fc13e87131fea33f484980c90b670a9c15f83270d1e1a4c67f84cf19f113ce17f82ef101637a427985b321ba05d436981db224a39ca369c2ef21ba4494177808300ce39cc7618dc904fa010c76e9137012e0afc193868f0d263b7c76c8207099e419a2d9c08f22e913ce6f482ef0106019c2798e2d21ba1ce410085b31bda37e470e91332242385470d8047095613347f045b3a24a) (ReplayFast.packedGroup 6 0x10e44218371081246c4825843710a5102604884092326214a204c0910812210a21bc0d901aa02244ac85c3086d102621c8371010e00bc00e919310d624fc48c829d125e025420a842b1a6636041b58d6c816b023404485ad0b4e024442183710772218420491930169216e04480871a5a46a48cf836b1bca365a05ac4390d7e0234044808b016a16442c580871a5a1af42d6802f003a21ac4298095125e10bc362885b097d21862048861232621aa430c43901160224152919310a6065471f8e4906d6379a204d19312b1024e204857681230ee435f858b0872152c06c80d50126170c42183710112024442889430b5e10de0ca8e5f1bd60dac723409186e2210c04984370d7a152c06c80d50b861b1442d808d010e00bc00e842f097e024242dc0d9019620e6346850a8873035c0168262886f152c06c80d50b860cdc044883910d221b40ca85130b5e397c2ca8deb06d240aa049c84306e246c435e829d10b60a7406c80cb010e00bc00e8505085610dc0498850886f024414ec08d010e00bc00e842f0985024e4968915012a13e44a384171b1d0246017801d0856022c0168091126e243449a8931048e0a9445b40918a960364065808700fa00bc00e808b005a022422385050856024442780951242091c20d823d1ac1024620a84f91cca385c79d8f991b1e078c08d8065053a0a8421b843901260244836485b8a96036406b802f003a00b4434886310ee18cc437843104c621cc22788610836096c21d8f169087231c42188b9236222cc42d802f003a022c01688c3234622fc15288bd115a10bc12388b7883208f47534843916e0ee442148b7832a464c2c7885b01b20354043801d011600b404485c3116e16bc7298d47058a091c71d4935a34624d2696cd3d1a5a0dac69c51c7902a47163e485329b731f2440a4dab9b7236ac0dc8d18a38717c46ccc7f30ec934be6cc81b7037634ba8e0c33106a546fe33491bd8fd21c0a8ddcdb5037234426f2c1bd1bc946e611e91b78bb217c28dac5d9054a191a8d9c4850b2546c604680890edd36666cb8d0b037236628d7c5d9054a46ae2428648a34314d48ccc353232f1da43e54e35810e022c0448d371c660b0c71a476f8a3a16a21b8c0d5232e46648d0802b02e2466c8c98857118e25ac19b819507261de43f183710d421adc2ca897f0b5a1b1433a898686e3465c06a802b02e246ac8c988c7066e05648d0919910ae466c4b5819507261dd43b78371070e0ed445251ad8b5a1b228d5c02b01aa46ac0b8460d8c1a1aca8d0c02b01aa05c48d091aba326242a8d4c0870112388c6d481bd1a7146861e1802b01aa05c48d0919701aa00ac0b891ab235246648d6819507861afc36389870cba231c19b904f0cde25fc4c185db235e0edc43d51af854a0e5c32388050eed46b68c98856a35700ac06a919b02e146a68c9896aa34f08f479251a581ae032c19351a3811a022c6b251a18ac61b228cfc0870112389c69e81bd1b5546761da8156a33702340449190a33346641dc86bf12154666043808902ee05ec0eb4d45837a06dc6a2519781aa00ac0b8919311c5465633786989c6f357c0dc8e36a327162435f51918a4616dc2d5518f81aa032c109518d8606089c1325065a0ca42028c5c2fd22ed462602c80ae8d3f1a7c3528558a29b05bc28d85410ae245342b951818ee60e428bec22d045e1aca8bcc08305ce1c0a8bbc21f04c945d67479151877e02b2284c1110a11453e3018442a297046c82e513d810a134c3d3513b8522435c787513183f20ea40d55127821a44760f980e6a22f0434887c1f501cd441e276844ca20b0bec16790f784420ad2875c1f3212143760f982ff07de0fa286bd0d7199a09ec77e50d7851e09d41468cb4a17f01b485f497b8a4625ea86ac5d90be9434602f911aa19b129c2528d1c9f3f105c2428f9e99c7338c21f50cb8f5e006285fc0710ae942f627686c48c33043c0808d228813158420486c50c32112285dc03b216f129c04c50b388ba110a858c591090d42b630f826aa143190c244509f83c6046c0cb509185fe0fa2846c0f709924172843c04b229d41ee3218666a0ef022c18280e68e1311b4298870900ed41be09583a70b6e4142835c11702363432384c709027d419e0959050a0bb019483b4ffb80be00da7ecc5e30d651cfe178821b06da097c39f83ca9f2f0b9c10c82c1054d17f626c85fd08813e1e07280d31eeb441c1324f6383ee04940b84f5b8ac23cfe275844c9d8713947614f3383ba41ec0b14f2983f20ea418283e8865b0bf41934325865a03441924f278fe63c962eb85f09e4714442bd85349dbf1fe43f64edd8bae425a76dc5230b493b6608f81aa9d9b14742a04ec3880a1122755c5ef08671fac40144298852008c2194e8f820a02ba746c05909720ffc2154e87866239fe3b483509cf714742a14e738f861fbc2f786a50a6539a628e85469cb7146c2a24e2d8a36150a70ec33906c13856400875492fb12542d1497b834616924b7c51d0b4523fe18b90f691b319ec07348998276070a438c2b10ca9202618e8698872b0204041897d11fe20244bd866f0d8e0f0c1e888d9072a21c43bb480991fe0204041896f10121dec1d683b511b22264704c333072d25be4b780850106386a438ce151c1221c270dc5d90c913856041807f0eb20b2c47f83b50476)))) (q (q (ReplayFast.packedGroup 6 0x10640a584f101be036c03585ef117e1a7c4bc845d0a1a170c676483f8cfa189a36fc83f029600a400d86df085e31aa426c511207e406c79146df907e1afc2bc806f1222162448b85111e461f043e689270c663994491891f11561adc2eb825b0ab61b7c1b28dcc907f01b4035883f030e083c636827b109a052c038806f0052006c22e8469085e3c5a636c83f029601c4014801b18da18cc2178ca9124d31b641f8c6d029601c4014801b1cca10bc70f8ca988ba11a47b44c6d80d601b40c3820f029601c40378f0508ba21364268910907f01b4035883f1222061c107884d909a04ec1da8884907f01b403580290036061c636820f107e10bc669483f98da01b40358029003620fc2178c72907f3994037806b107e0dac1b483ed195120fe41f88af02760ed443e4c6d829601c4037806d00d6114466a8c75195a0dac7328cbf115d31ae0388c6b08ba11a46f14c6b80e201ac636845118d54086014801b085d33e61fb8cf89f7b220411f88f89deb3a6c1418ef49eff0cc411f85d71e4a1adc7f54f7380e201b428d85729e771e3420f414b82961afa666c26d19993cae038806f0cea189278ad19721553bfe80d85328e7f01bc0358ca70e7e3bc273fc27704e23ac270fc8ab04b6248a708c06f00da35c619c8380997f106445d414b80de01b42c585890d7a052c3628e1f10723e2c65f8381067201bc6b88f2a8297037c066814b1c2239fc285806b19b2037406682771e8e0cac755c3b7064d39fe70886bd0c663804014801b085e01ac77f8e7f124625244b6841919a609c475f4e7f8052006c217825b1d5639fa77fc07100d633541388ec09d57180c7554e7f80de01b473f838311553aae038806f00da01ac434843b0d860e0c45a4e99887610647b44e9780e201ac66a8e9184ee3d0a73fc92304b622ac1ea88e49c231af406f80cd00de01ac7848ca70a161a4c7788e010e7f0a0c74a414b8d7a037c066814b0a1620e434986330e7e38047084e4588323c5a708c06f1c220a341438e929c2301bc0358ca50502323a700c01b004e339612483bb048d1cfe014801b085e01ac39f8ce5129225b420c827504f6330a672c06b19ca180c13a827b199d3396038806b04ea09ec662473f80e201ac491827504f6333c3018cc4829701bc036873f0d8e052c65f83d507020ce46b88ce48fab1ad43ea903e9ae301ac00d802704de09ec1248c9c99cb39fc472414b8d8e01c4037806b0052006c6728f1f19623844037806b1962036c0368387051a0a1c47288851df23a7c1e883ef030e39f40a58ed9212a213472281b91ae13396036806b06d609ec63c4cbf80d600a400d88ab115e3a4445d842f04f61064674473f8d7a01bc03686c30706380445588b51d220334038806d00d609d4137827b19e631e46728cc9193a10ec0f48cf1059e1cfc65f4e91915639fe038806f00d600a400d8f1f1962384622b842f1e3538060378e0106d20dac78a4e0180de01b470083671c21387e037806d0d8a20e47958f8b06d6387a41cc0df019a20e2732c06f00da0f541c14e5f8042098a723c6eb0f36117487942318d5a1ac41184e3b857a0ec415b4e3587ee114c21f4545804600a401780351f7a1512719cfef089137ae27684489bcf185c8bb4de58972368e1ff84989b43077c8344d9f823206ec0cc4d9d85da03bc8454d9b8b3a41426cbd04904c5363e24486650fd21eb26b6c3b3015535862c8819e9a8f078c08d81649a6701940f587029a5f1494696c40d0d6525ae2cf8fd292b30bbc12f494380ba10b249fc1e902c924d60f1811b036e4322188c0690c060214321821b062224c615387530f0e1992188c311237a1992497c1cb1db124b6274864b081a126a48cc8050c89237e40287e091bb20043af48db80de099401680e691af0cdc0ca9020919f19d436248c38c721b0245fc419117b17642f748b982de22ca351c6a10d46468245bc3d50d9122ce29185a31d8615da453c1f320ed21fe31585d70bde12b443bc7b70fe921ce2ec8eab0c8921be2ec87ed10021912436c059016521ae046808b1ead21a67b98ce108ae3dfa430cca71e06115c782485d8c721af2423ceeb1e0e190c78844398bb217c473f87f686e3162c35f429f876e024604888e30122217445380d901960234043807d005e0074045802d011210e41b886bd108e236c46f91a311ae091c46584491faa237411e825b1d3a3a6c6ad8e911c62323c268843b053e078c08d80eb20b9216e3218efe90af0da474b48478c66237a1b8c6bf07720dc2421c7cd0ab50dc62c58091108e229c21c885d06e200ac00e88cf233a021c045884310ae366c6858da11b3a0d9c1618da307de367a42bc13b076a21fa421c087011234bc42d4091811a021c045809110f6210c8d8896b10c224e44348983054a12146bb809510ad21a6048886890af0ee442b4869a346261a430d1b112d621ec06c80cb011a021c00e808b005a21844c1865712ee130428583b9076a1a4442b88a5049606541208e3490c321ec15291b112d621ec00e808b005a02241dc83b510ae22941258977032a090471948438122210c1b880d7005a098c430486387861b1a430c92b12aa21ec017801d005a25dc2178247083208f421b48539e36385c1b58f6c886f3afc6fb836b1d31102611e85f681230ee404840b58d1e1af2048c0b50122) (ReplayFast.packedGroup 6 0x7a41918e8b07de3d9a635c1eb0aaa057a417c0df019a01c479b8e9118f63cdc0e8806d00e2381c08b8f2719da3ddc07b8c6b1ef607ac266882f01ba036c06683ef042606d47b0908106c60ecc1f44f619e6e01c40e8803d00da381c08b871320c204fc2979020905f01b40388e0700de3c1403083831ec20bd41b6882f0db531ae0388f3719da3ddc2d68c6a99db037c0668ceca05712d47e4901b9cf610aa7f0c0cd003612ec8ba4f899f1211a42378fae9f133e6423a8f9c9ed314bc09f4f2783a204c4036806b030d391683c811702ba094c36a4e2b84e23aca6f1c26d1989375e0de8dd69bbb020c10d86d09baf03b404c4cbf808606ec09f49338e161c82188c0db004a07241ce81aa8487010c076893283a3037c0668ddd0a16141465f824303a201c4037806d00d601846348cd5194e31c466984d71ede07ac2aa83f710721a4c48888691982180c222879f1bae317425b8cd71bc60c4416c8cba9bbb32fc121807100d63354669845119b1375e03f82e901de1c1263cc45118f1375622d8dd4997f037c6ee80cd0a16375c65f4ddd9bba11a46eb8f269c3f0b1c04d4ddd9bae090c0388f689baf117422b824301be0334038806f1c8a31b674b8f031c3e142a4b0c7cb0ed20d5a121d02118da01ac4b080df019a01c4037853f18d2375c6e684631bba142c349824298db2584038806b204214fc6348dd708ba376a4b0c9611c5601bc6368f0b1e9309dc7a44c6d80e201bc2308c6c92c307442d690bf00e201ac66a8cdb0a9a1afc4b04f7988be11ac6734e2b9ee6037c06680711c56037c066807100d6335466d845f230e337a715d1871c553dce0388f731ef2118422e8f889ef33de42398f769f7b3ef47cd84771f393ef6236846f1f613e4e22b846308c23e9a7c8c46108ba118c7d94f839b3217da7b9c07100d6335466d845919b13dc667b845319dd378e066801b1bc53a16744845d1d093dbe66f845519a5387e3498e1e9d2301bc6548e451d2e3c1428586931d213cde038806b19a93c9e0388f769bbf377c23984751f61377e7d684771f5d090e13b8dd283a301ac0e8824318d120d63cd90891fea422c006815e84870744038806b19aa1b7c12188349bab115467448358dbe31ac0e88dd500d6037c0668cd90a16377c66f8693198203e40378ca71072338430184d9122201b463881dd00c220d48df4eff8fd219a26efc06b03a2336c014801b08aa334c6ecc53f085d37560358cdb0302322a6e8c6ad0ae533366668cb49b1f02047f049518f521cf2121c57912a1074663580df01ba0334038806f004e07446ed8dd71b9a141422b8463094637546ee84b5107237646ef84d107f60bdc3018d8f0c82190c71d8dd083a3090c0c08c6b01be037406d80cd00e201bc0138e2b1dfe3c2c7bc8f8908ae141441c8f6f09463e4c25a84d905ee180c7c181d107f641046c783ad0c82190c15e8f369dff1b7c4a8c5810afe25447b989609c5738ac23b84611ef938ae7bc84631f21090e036806b031e090c36f80710b1a14fc7158e979d2e11bc22b8f7c9d2f3da42318f709c57037c066807118d63914285806f0d2632fc22b8e2a9c8b3ddc6aac4571ed9090e63585871aaa115c12190211ed9090e231845701be0334037850b04861a4c8108e2b9e06387e13b8f408e7f39fc39f424380de006c0138f0f04e209dc7648f4b05b60d7c1214de383aa02aa6aac0df019a01c47bb8ced8a1632fe038806f1e0a09fc74b86931ef931ae49d8c6a98f701c40378c6d9d2e3c12635c06b00e233540378f0504e238047604c6385ba091a499c1bd126531866308e2b03763552630c1bd036e350262ac59f0972075a629c4950ca525c61b682f51e6525b605484c49277117422d806b19be114422e806b1276334a4afc3fb090d256e3018668927700a400d893b085d25360f1914a9277117422c806b1276336a4a4c94918c631440dc8c609293252462a81bb18f525260de81b718a5251612085f69277114422e84f709f213ec06d80cd00de01b40358061004a006c6538c7119a614fc63488311276251448883ad076e0ee405581ab18ba31fc02181bb0132078c84749458dbe261249dc4f909f601ac0368c7118d2045c29781871fbe06d40e98c5d008624ce04c9123027d20c6035807f010a20c462e84b919ad20ce82e85871065247e035806d18e2078c0ee8c7f191607247ef491185ee0ba4670868f198121d66548cd490bf144448846df90be1afc35e86df00e200a400d802710ea162c2c488a911d223c470889030c6610bc47c82491f7a23f420c843b1d9d245e673827b1e2d24462eb87d490eb1afc2c5885f0d7a1b7c35f807100de00a400d88e90b12240c478863311fa10bc47c843b04b63912432c4190a223bfc81f485f91ca1b7e35f858b0dbe1af2426c4a308611b7e36f81310d7e18a42bc8589109a18cc493894d12e2257c20c85110a6a1f1c3f98409076e21d2426c6bf0b121b7c098857910be247c4b6895b109a251242fc6df0d7e162409886290af22194488891712460edc288853510be1f1c11e8f2690cb1b7c35f85890262052c014801b085e18a4038806b004e24cc4a4893b08760edc1238865047a3b3c2348c989267052c27c86bf0af2106429c87c70f821fcc3e6893312f3175c2f7495d8a2240fa499c95d12661afc2bc8511207e)) (q (ReplayFast.packedGroup 6 0x482e3fa87f70ed21f241aa86a90a6d482632e84f10c521a52903c7c90a7148168ed8baea407126c8e9c4dd23a5480611f8f24a3ff13e443f51fd89ba126a8fdc3df0d9147e627c84aca3ef106c80451f5880a139424d51f3938610644dc51f1896a13742a0851f0a3a12828f7cfbb172d47b601984a0a3d30ffc8f451eb90061fac45e51e98b1615028f3d029072d409e09d9026a3cb008c12442098412039a8f1c7c90fe947860fb81250359477e3548534a04f3eec8138f22a3bb043c28551db87a21b22697cd2f09412ba61c38ae89037149c359480d903620328eac9c317322b8c5c7813b070e47048ea8fbaa3b30f8c36451d781fa1ee28eac7630fbd474e27486989d573aac0c751d1866636e28e7c6b51fd5473609d8f22a397106480551c98af21afa369c3330d6a175c36951bd941604ec61451a98ffa200a8d3c1ef01cd06262c681889e67019479951a18ef60e5a8cfc58117ed467620c90d492c3258429c51758b0215ec5b25165844e0c0c15e514f823e055a8a6c5810af62f6a8a5c1ef042544ee2bd8ab4a25701cc89d512780be10b23a5c1ff0e95066e0f2819a8177079405d4f7380963dca723c0f71c8d448e8d8829c9b3b01fc6ce487f882e21fa7dec587229936c60f58db08dc303dc3704ddf89e2377a65ec087197932fe08c8cbe9c3f011470f4e7f84f639fa6eec0671bb937562318dd49f273e4c7de4d6183ce358287ac4d9229d43ce0789164a19f0bfc89350c98222433a6c5c0431b15209e0f4882699ff03c467f46ff89a21bfa411c2f3104520860348820903b00ec40e4e0780be381a645c4c91915318e17e8c62862307ec1884dd78086375a196c109065942b618590aca17f04148ba504183ea410203dc10900f5203e075880e9b3707ec6cd49118c22244212ec30504b9317e0fd8c5ea02319348084fc186063f0274ec49d093614741ff85469a8341a46a04c9b9d6a326c13b8e9c8347068c2d34e098102020c704506d89de0c1c07350698c06189c1ca500d84820b2a802c1a31b113f9e10f82629fc30d041be4fdf8cba3e461ea86c69f0b18b48d34f7b85fa09a214bc2971e4a1d163f787449ee714c40a04f6f8062007c1244f61a1ea000c0088ce29e6f00c41d590490766148c0d64f27820244aa77ac6b107013aae08e81909d2f04140584e9189d20c1c327868a92b3086c4ac4e8b8a4616dc2b74e858b6e3b6a722c05b02ad38ae20d90d49bbf11747c4481b9bbe206a406cddf1a0620346834e0d95222f1c09d89d49bbf3e446ef4c239846106c6054d9b825a366a65ec06b01fe3f9a4c8c0ff197926364c689910836263a703c2cf1c0308841234d898a3a16926b7c1fb1db133b6359840319bb179401b4cd187fa3f1a645c3f9094a121a63fc6131bd531ee113900c98e3017c16a82468b4304b42d0905098db3bd413b8e2a98c71854134495b8bce124c329493b9276262411f8990927708ec11e899a923f087c13549118d5a4124434c2fd04c920ce02c80aa9063071c056482f838e06b239fc5130a651b6e2c785c28623167c0d6425d87364012128c1dd01f241720e8c66f0d8905767fb844481bb01fc0428d6e80c320bc0e8806d00d6006c013815d18e2045c0308f7319b211442658cd304a207ac2aa825d19820374021804918ba318c64a40dd80d605740e8806d18e2045c0308f7319b220bc265845119a609440f5855504ba330406e871320c23c9c810806b00da31c408b806f194e036c066852f027e06d410983ef0b0e0e0c668836d11690976035806d18e201bc653802900360ba407e905d10662134418425182ba01ac41780611276336206ec15d00d620bc0308cd903a201b4638811718d624ea030c15d01ba018438c87e9105e01ac7b7806f194e037c06680710a1620e4488886909b2256a030c0df019a1414417806b00e203740ae8f6f1e4e20e443484d901be03342858693198201bc653891100da31c40e881170e9e3344669804b01b60184251825118ba01fc07783ed123e084c3d381b50dde0262128c1d307da3f7a0a5c08f098503760e8806b00da0574638811700de329c41780611fc231740218251094612d466b84d107f6097464580dd0e261d3c0a58cd103c60c4463f40dd80fe01bc0358ca701ba018401387a90de21b446ee8489042e32ec3208c95056e0afc167809b01de33020a5c15d00d601840e8806f194e01b46388fe118ba0944251882f096a335c26883fb04ba322c27881170e9e057c668854b0aa2155466d8cdd02963f942c6851d062216a212ec04300fe045c0ee8dd701da1bcc37790790daa1e9c12e908084a3037c066850482bb20bc06f80cd00e21174231815d01d6094474b8f8d1b12094e25d850484a3057407a80eb105e117422b82511e8e3d047f08d7c84a3037c066918702ba03cc075882f08ba0334038801b1b0e3a1416f912a82bb20bc22e806f02ba3c241388e011d890576417845701be0334038806f18da05741288e010e7d094606e80cd0d263aac399415d905e118c06f80cd02ba3e1425a850482bb20bc23181d100de3c3c13b8f4b04e23b240368e0d022e00f4030808509a20fec12887130e9e3d9c1298e8b02ba077472282572115094e06e80db019a0fbc10983bf064509460368e0d00de3c3c06e80cd00c21b446ee825304a23ce436d82cf03ba) (q (ReplayFast.packedGroup 6 0x197432352958d72471a2adc5170ab54a4e35f87f50af21f2439f455b8ab61652948c4e10b851b8e37187eca51f36e429b528da3e21b22945c4eb0d89485e31492168f4b1e943fa52898b0a38b2943c14d0b16150a942c5d90c8d4a0e12d8606a5031b1c3e8c4ef0d91156e3e8855aa4ff139c2e1527d89d234b4250527b91be191293cc0350a5949de29b91e3117949d63158f24a4e709048fa52718b0222fa937d0250fd949b61a7844ea4d7106c39f9269a3c617da933c41b23a949960718504a4c7197492952618cba218a92fc4e70939497629286b2a4b741843cb49bb866226ea92cc57b0b02464c5ec49bb847626ea907c5ad241d495e273849aa4ab105480552538b5a1b12928c3b9175d1ed63da87c6a49f144c2ca524d82de0e124bdc5b712f545361c38aea8f9b1f3481f4c13a29a304a7a4c5010981336e7858f4919b5304e609857f179d492e24e90e189ce4382924c0d30b850d261a38349006d4236042908ca48f03940698326a48b130c082850aa4770bec15b51f9860e1b1a8f8c5c309de1b1a8f7c0e50b8547a624291f8a3a70f3c7f04dfb84760d426fbc4ed088d28ee01b834719d9201e4038a3b08d2114464c4a3b9bf6155476a48079d9e15546fb449f87fe127a2acc5590fa31f443ef44ad80aa02aa1cec39d100e12b41d68a3b175d201e40384ad073a28ee51d84a1081647a21cec4ad0a3a0e742d24a3b875a0ec48e94a1385fa1a5a403ca3b24760eb454383ad09022e9c1c588071fba48345094807947612b41d68481174e17648f886c50cba19142c388070fc647bc5cf52438bca1aca920c055020602aa902c6ad04c2189a813c47108d6117c7cc4a3ba3b628ea802c23f15371d8c3f58355204e17d251dc4ad07622a1c5d38a9b0a3a16940d38907147e123404684810d8a197433d8a3a953712b480289cb174e17641d88a8709022df451f809504822a6c20b8b70a04f103c09885468f6314742b7c05f00b6151a256c7b1095a476c5c344ada3b60ec481387b1095a233c8e984a120021204362865d0ade2e142ed8645100e1f8c5c08fbb16fd409e8ed87b117152e761a083aa8f631ec48ed84ad200212049028ded094215bc1d98a83173a2e4c81389c6a40b1ec4902523f8a2622fa8ead1c5117922fe20c88bf238b47143fa4a5b883638523d8d1fb095a400424091db0f6237b41d986c509421974205840d0d660cbc2b78a5b23aa176432288030fd608fc2f8923d8c521af252dc8cf14b515be205856e94b7120453d8a7f1502296c53e85111f76176435b901e8f63476c46784810d8a19745d385d90c8a200c3f58bab0f622dc291dcded093948e63f4879ca46f098c313456f8b1215ba91ac581083214ca919c05f085d48be20d8e72a45b034c0728322a40f08fc70a51f3820202aa8ccc5551a4d438627486c49c57466429c4e158276482c86a499ba40e1fd248cc021215d12b625691d91336476c48c86c50cf6197424683b1011a12045c18b87146623a451d4aa58fe63e1251dd0e1142717641208645086638524cdc9190d8a197446783b10902284c5528aa30bb6191440187eb1542233c7c28aa293133a141cec39d0d9124661d991db076228ec4e386c50cba0ecc8ed8481131224642ec864510061fac4c5824123e6435248cc6c50cba0ecc8fd88cf13f626ac2ed86b70662191440186c912321ff24c4c8cf0902266c4c4922d133928ee8ed91fb119e0ec4240922f027638ac5d18a3b17522b9c120833106aa1d943f98f250c562db290bc5790d8138ae09d86c50cba47ec46792170d920e742d2850f2466176432288030ec61f14715853704821064517523397422b8c2ed86b7066246a4322521782762e9c2ec864510061d8c51f921715d548be8ed922f150548c612d8ea2a45f476c46784810d8a197453f8a0f150248b62ec864510061fac7c25209958618ac56351f586620d428efc5890d8138562ec90d50be2103c31484c50d2a1a74047865d061e191470a82cc9d17477c1aa4e2b86aa1aa435f86bd0af218a429a91e30be12dee35883aa8f6318ac45f44af8c661af2256d1db076612b44de83b123b612b43d88b8723b647ec2408b8314662dcc56e8241012a0cc4257876513770e1c1a844af8bb21fcc3da88050be2482425747b1a3b629e4256c3b10766476c25687b1138e0ecc8ed84811386262c4dd85d9048238ac91687ec8f630ecc8ed8996895b476c46783b109021ec42568b7b14762e8c5d4841b048202542eb8a9b896221dc2fa49198a1e48ba256c3b10f6204ec8ed91fb23ea120454d8919083612b43b287c70a7214dc2bc86a90a223a2c1aa8241146924662ec8adb14620cc412086c506aa197448c8764895b17643f987b5100a22f42569209a4121912917c39d0b492a6e8ed83b10f6204ec5bb8a37012a06d48e9849b006a00cc011824b0166055c11d8d108f63476c46784810f622a6c50c8abf158a106c04a85d709621ecc3f585ef0c562a523d8c48114fe176453b841b141e025425887b1245b2004907522ba3a6126a914c0570165489e0848322a44b144429a4d2d881634b2911c1dd20b9488635e863317cd474e07280d323a5487e04a84b0a43b0444191521b8482025416552198ed20d5290bc241242b0cc41aa521389d2039a8e9c32323a5484627884aea41f1914906c65d0d89) (ReplayFast.packedGroup 6 0x3ae277ecea305063bf29dad36907aa1b1c1f9821111b14c963628f5d0d8d4c6e02693248dc7144c2ec841b0bde1214371501da012144480e51b38a2e46ca713c5e1263534f69da8d3d0376389a748c68f1d214ede3368d56a76b06f469e53b3837a06dc69c53b18612098a9d7c1df01f61c123e8c7d10d154eb618382bca757137c2264f4ba75a4ebc9d58f4b04da3c3a9d7d3af050a09cc77853af9d6209e474a53ada75a0a3c144827d1d254eb69d5826f05023bf29d5ceb91d4609d47644e29a6661b226a9c4170bdd34fe69f81bb036e354a69fcd3f037a38a26d4cda91a3d35466a88d12a7533f1c6dbc0231fa936be6d681b91b7536a66de81b91b5d35466d481b91b6d34f66a881b71a794e9e00f8fd4944b08ec11e8ac2941b2834531823b1449283611f823d14194e96624862d18994e8e3188c48a743190c492539f807e01da9ced04904c94e6e01d80968237046c0af5399a2fa0ad29cbc1f907521c526d1c4e71b454e56113861504c94e4e2c781aca72345f4807538f87f61344220538d807601da9c5c12902e14e260d59383803e4e0a9c3c33707254e160fd81aa9a77020c0408d3aa70700cc2165381806a00cc1a584029be337cc1b38df0a6ff3e4404846f98f261be29bec2270606098a9bdc10905fa0caa9bcc4e5080a113a9bbc3b504894dd61ff9256a6e712542d45371861609a29b7c4c909f9092e02f824a9fb30ce47ec92fea6db1ab42d285a9081a495a9b5c4e7093144a602e9128a6d3082c1e983f2a6cf017c9854c778b6e31da814d0290b2941f60f78089021e41f29b2c1ef03554d7607e84fca6b74124133534f8c2e3f42991c03d023206dc0798199264601da8a9c1eb0a9e4c22880c4d71c69408626585511c69245e085806b0402440245dc4d107f610fa45ac11903b60662457c2b9056a08bc3294895824a0c42384c03d0e11223e0f5915291170fdc2298531083d221608592dc910319bc34b487d8cde1952403c80710fa241c732935c900f21f44408807070e22d2403c87d0dbe16b435f858b0d7a1b1441c8881110a0e1c038806d00d600a400d8027085e092445d823f100d22161c388aa910339944728e6510fa1b7c35f858b0d7a16b4362888111e201bc03688390dbe01c40359021110a31cc2aa8916910b106447c4881870e22bc73288e890fb21f44458371114121f6297806d00d6009400d887d0d7a241c2c6935a90fb2214297888f110221f4014801b11421b7c2d686c5107210bc44a460b84b6182a44ac07100de01b403586df112a4d3a9b1c7c30f41225620c88949103399444050aba6c242aa8e0d1c126c3465c79150b9832a42e238fc0f30e3d4d7e22b8fa4a6bb0e1c462535b831e06341078156a6b33c142aa8f0ca6af1abc1c04cd5994e180c66a53559dbe18229a9c55519c54d4618e8696a69f31cc1b585551e2d494e92986dea69b0c1c8be8e3aa697187c96d4e478996391a79bc0a9098532f61008cbc9c3f03bc70f4d8b81da362a1a3c3471e6d25c603389709a6b077c69a483580ca20d29a4c1dd26114d1e234804100ed338e723845d1fea204c00a800519c52536040894ca68b014481e45e38bc6111a9a1c6c5061a1b229a0c6890d8d4cfe94e904ea67b04ec855533ba02a1a6299cc05d08554cde08790a491b319e446c53358602445a999c3d907ae039a998c4e30d894cbe02c805d03ad4cb632a8fc10c4d4cae043808d09854bde7c98ceb25ee341a994c16707014c9e358837ea64b03fc0575323a0e61b9a990c4dd0a0919de336867705794c7e0f79050a63b07cc0eb4fd9843e411a46ec3391fb10b2615282c88c8f0a9497688dd0c8d4c6e3368654a6333cb475282c71ae54c2e046930aa62f032c06b8322a62b0bec15c531385f60c0432a531185f60ad2987c2a50721499606792648daf038436b50f3808e43ca986c5050d3137860188de0a6170ffc01b5309822e057a983c0f3040d4c1618282bca5d34ba450e53038c860a9a980c40b09314bfe0b7904706fe4bf61848264a5f713ac22452f98aaa25327aac3390d6533266648f5308ae3d5297bc45519e94bd692b85a8834306842d252f3a5be1aca978c03d00ed4bbe08b92229cff39fc95c52ed8476429a975c1290d654ba653982a515954b9e22d847519a94b9632c867305694b8e19991c6a5c30cf419f8036a5bf0d0c96f50ed80b243b296cc1ff031d39fe96c8e7ea5bf0d1401b52dd89c2141296dc30b04c94b66141826d194d4b5e66f8f4b04ee3c3a96ac16f07054b4e358837ca5a32dc42c08b8a9cff3bc473f8cc09ec301a47b052cf8d8607fc1c150d7a1ae0a4c147827d19494b3609081230d6508261068208a58b4b14778827f19814b2e0fa8df8a59314ac2d252c786020caa962c2790522329a961c25b1e114b068a68a86a57f0bec1934e1799e21b1a709cf8306a131ce70b8c7308ba384a95eca5704822b1a95dc3fd089519162ec8644a573325474a82771d614ade0308928971b144c2888b8ca563106c95852b594b2090456652b38ffe1f4a958c41917814abe20c863108114ab61f092ab8cf61b1a954c06111c940ee110903a91bf191446f8596a54f1acc66ec5e319b94a969218036a54710942a352a1806a091a94fc5251fb14a7633a88cf0d2e3d7434a529ba04a493a94cc7890ddd47ae8f59284a52f))))) (q (q (q (ReplayFast.packedGroup 6 0x4340c3816f0222348c07480d328ea373c68f90e308ba1e7c376939f00ee09ec688803928a6344aa3ac1111a46043468780e901a6033c68e93470dca1e24645858f0b96170c693547383be0bac3d3545f86f6346c185892d02ce05ac0368363011a13a407380e928be34940bd8d0f28ea51cc68a547583be020c17880c91b421e0c0da9135078e34341c581aaa8e70c2c113864f1c7551c61d893aca8db020c178908aa8bf01cc68c8579032204341468d16925b517c628816f1a3224b469184cb0992133c68f8d211a564de430f946c925b3464a2f8c51098e05bc0b5806d28de347ca3484d709a213646938d211a5651ac04685c31a26166c1bc830b0d66039c496864b0c3614043e8546f888e0d3c1bc946d84f6344aa2fc17d28bd51ae13d8d18a1f70ba41778d1721f63452a34c4d709b250f4693545f82f251a4a2f8d22a8d305bc26584c91a3e3fb4690545fa8be042c0c8546784ee344aa2fd45f032151961a78fc6a8bf05bc0b5806d098e34649d48d1f09a213646908d2b011a039c18583011a2609d468b4ffb862234323dec2871a311d762018ffa862701a4264808501f61ef422884591a3a3494029877f1a2e4e54a2f87a70eba3464189827505020afc689910d1a21517e0ee817d1a151ef607d8069099202143de8d17272a517c84581dd1a16518e0be94618b9e34923dec77f1a3a03ec1fd84c928c2110484487bd26dd518608485f921063f5468c8d11004209bc4348d12a8bf13241fd908908824d762fc935d28bb34448418d1901a245dc13a8d12a72b0b9417382e905da345468993951a55516ea2894598b96343aa2bcd1128ab0a1468b51999eb24662a25c4d72896349aa14d429289351346895429926234ac185861522ee34449aec2811a3124c6a2481791a16515468b8d19289a344c0c28d2509b2041c3a88d1d08a638d43cd90891fea1ef49ae836306d2346c1848930a6bb01ac0b0816320d607640f481eb0112346c6938309122e039c69184e728524d72a2ad44909b21dfc68e81851a4a114c71a879b0f3a42247fa86dd0f7a3464a2a8d1305ee180c1b5825f00260582a2ac77f1a3a041ca2a8363123151560838d4702c634340ec80b703d602248788d2709ce1384690936f1a45513ea1d8d12a89351242a8944ea8a7087c672545188ba1164628944f830a349272fc28d1a3124c672f8fd4923324647ea467785e624c2331c4e7081516868c6937d00de0bec1bd86630b42342a331c7190fd24df48c685f9044e0c0c06783dd04020cac8b28d270cee190469584db0cc516861b183cf065616840fc944e8b4343e49dc8dec879f0d8c1e983ef079e343c2d081dd20d64202a27d0751a19513613a8d18a89713442658d211a46023448b544982f2342aa23c59f2001511668c828d18a1510e8c68d14a8830a0c688543f851e3462a1ec6c31a5550ee89294399a2250de1378d18a86b180c1fb84d9088950ce07388d91bda138434c4dab9b5633ac22e8fa29b57114422b8d009a7b34f46d554318abe1acaa17c567209150b65c589cb02762a1aa15c16d031950a625584a51a41509e276934b0c3e00d42274c2398463112a12c55102c5508e0e7941ea84310147e350efa1de2042a0fc05502ad1eee252936f0c861eec3d48488a83b01740ab536f894a4dba85ad0b509f9506e0be8380a0f70bcc83d52d7a0ba20d4962c015087d3a8e7518ec91e1e09c466f4ea39d4609fc1398c949d473a541458ca6996b32d47518293191d32d614382891969435e86b92c525ad36a609581aa999b3334a0e8da928363334a0e8da9192550766668285051609cc652541b84f2323aa0cc1952059505e22e845119dd4fd62338faca7ab00849fa5253a34619bc92993d4a82b0a94752527b811a022c04483ab0d6216a28ddc01d005a09227c4c48524f6164a710c6af0c4136d631484631f11369e8dd8da69a97352c71081bb1b69504e043801d011600b412482e28b0b036406a91b10b0a170a6d4c27f05220a2c7494d4d8d86169a630c1bb1a99316e6308da898b33164a098c570582316aa09c2c3058a324a048c0d701aa02441f44e638196398a65bc3df1739328e6518643196d50461d6829ea1b318a435e89770c6224aa648c82121b2358262ccc5919220b1c65c53c38bc24f0aa07c03500660d2aa06c0330a52502e2d493850b4550262db86c4a80f44b40c3540585a6428aa01c3d107aa0a7aa00c11703d6057a9ffc59f1fc54ff608b8160a7f712cc43b85f6a7f31a9c1a853f781e601da3ebc7950fad4fd601a842ea1bf437c45d53f3896e041426e8506a7e33fac2f753ef8de2375a9f6c7950f154fae25d8dc8a7d31bc404c53e783d24c229f2c0f7268d4f8e09d89daa7c316fc6f653dfa66a1a529eec69727b70bfc363488b8096222a46fc48511bd4f6619993d7854a0e5a941c6b725054f563378695264a1a5a9e9d3711ef61a5a9e8c3310d6e096c1c38dfb0c0e1fe43af53cf8bc219f432a53cd9fda189a9e5c23f070e0cc421c53c58c4e4f149e4c3750d654f1e2b08feca78b0c246cb440b8816166c25053c1a0924f029e1c67d0c4145660109158a7830c241ba8262a77f19f47c8533589de4cd29dec67d0d89068e24a81a2a777170436453b989de139c6ab4efd8cfa188a676d2df19d9333677e8ccd193d3bf677e827704e2) (ReplayFast.packedGroup 6 0x1d468980e3010a020405e8d211a1a10140fb81f91a16346c8b1854b088d513e68d8201219b172c6934f758aca342a5dbd1871a4625c403a8d1303b207c40f781f3289e342a4b8c0f701f63dd20b6c5f9292e31442d88d0f104a347c8c38d2300ea344c0718449089a3b0c1fe84070a96348425f8085219a05b468589711a3607e41008d0d0b56349c2c88bb6a92f17e44128d1f01c6526422483fd292e3472a4cc07504b2344aa4bd1871a4601d4689806703b24d1c372825b0e221e9c040800d1a1a42040fb8d0a904b2094685948b83fa07fc364493188a23d3a412d1871a46132c03a8d1303b2209468780fb12621554693820103f6513e68d8d0d20d60bd41b6948a9263461c69188251a1e03ec26589311a3607e4686894d00ea344c1748d17230e348c4128d0f099603ec6718c5100ea513a498d1871a46209468784cb01f6338c62880cf210634449d78d18904b461c69184cb00ea344c49881ef03ea07cc6288d0d1a4e346c07b85551049524e06780e30a1550de26b94931a3d461e8c38c512242344403a9436a92b0dac68c549389b6134c6958d21080a31fa8c3c0751a26524c69480e3019e09dc8c38d16a92701d413f8d12a87b1a4428551bfa2fa0af2862c0f901ea3dd668785b118a1208630b826480eb208468581ff03e2349c687807502fa171c69248219eea208403a4f7581c2098c01080cf1faa01d26dbc1fb0d91208641085f9019e36dc30a86171a56347c06787511a3a0d8c2d88d0f1eea348c8908d11218a34627bac4d907ee03ec22894930882346c3cd81f904023fd4835888f1a4d208606780e11ee9168626c8d2a80eb0384628807522ee0a2203ad1991a52314403181d90bf2185430b8d2b1a3e136403a8d0b03fa07dc0f88d1b1a1a343c17c808101e646fa03ad1991a52185469586171a3e13643088c51104201d469381f50b41208662880e104c6087c14445a1a87a343a03acd1f0aaa34ac2fc81d901c6033c1b181630e363fd43cf8e47104252542228d231a4201d422b83f5002200548428d1d05f20bb417984b51a36345c68a849b07a616849e254958aaa110aa1ecc51287a0a22a49c1d905f21364a4485551a4e07ec686906b291702048425489906a3ccc04194558022345422285f9231950f68cc8d2918a203cc070821f1bce45dc68f85f90c2a34ac26c8cf91a3a017c6725199a84a3142871cd1705223142370c81b088d056e1b18262804f089c68a8083043e3444685943d061215546938201042a17e48cc80270dc234840ad8d2302220a0c68b46e181a6089c11485e52486102e32a840a804f344468585551a4e085401680270042039c27084e71a4634840ad8fd518a1056e1fd8069007e438c370879702b61b428ccc21f1a2200b401394890c3e51548cc8d1ea913152c01a944b2912347aa1ec2271a2a087c688854b006a00b401382f31a5650f47ac8d270aaa347c30f944b89da113aa1ec2f31a560b9c68b9455287950e60fe8170a84b0a4c68c5109821236de7ea8d2900a236da196d109065a348a884c77f1a3a16c4687837b1a36522c1b191090c2e50942288d1ea2130bf48848264a84b17e430b86151a3e34ac26583f705f21104a12879aa6f7462c144c7bd1a2105769d78d1b0b62343c0ee828904de0a047318d291a26345c3bf8309021224647ea8d1d28960d8c01083f704ca17e41e78d23122e349c2aa815d02c50f3e48883750d661dfc68e83f706c60c24a2581090b62343c73181dd00d60c4c2288d2108821e6c7fa816321020f3c2aa906b26f60c8c69381fb09ce23fa9d7c5b11a1e077403483692872348c265826f1a260a241408d291a2e1dfc08482fd1faa347401083f708a209942fc8615088234ac3cd879f05f23fd49d79481801a4202a1cd0c5285309bc68954258f060f2a862d425218a0cb617e87330d260edc1965425851234a2862c2811a2d16c62d88d29020e346414494809b6f34441448d18926350e468945b19b6e347c49890c51a56346ca148d171a32061469294931a260bd41b381791a1607a4a1285b10e31524e34786150d7e18da6dbc1072872344c6db947ca18b24c46958107218a50a468b50c5861a0fbc8625491869e1122a1cc107287145e62fc83031a2a0bf468b830b1a5601941728eff22f1458e0f4806506da003c845909b213a004c12f400f801a003c8b1548f85ca0bf417f8d131a36086c1b68d4784be1d046a3548d9a56039406884cf09b2136c26a8d231a3e349c690948d1c4e142aa46c5b72001522e0ee81df1a160dec68d54558c2a34a406980cf01a2032ca458c510e3e5152a45c615051634a2a44c555290f1b0c69352eb86f605c409392eaa90b044469184c9099613342678d211a3e349c69584050ada37daa1ec10918a2044469180d104e2344ca1e948504c950f60848c5104e2344c068943d1a3e521c132543d821a343c0848c5103ba020c03181111a4603a422e8ce30aaa4e7c69386e50dd21e9ca3682f3287a346aa43c03501a61122a42c4c9099613346908d1f1a4e50bc9bc548382561acc01883090c36099230ec61d0d6552068418d10a8ff042ca1cd083287150dea1b8d12a8fb185c7c384488e3f01ac08480e6878f020405e80031a1a0f1c38f947b871651e60da81aaa8ef03a4066939f00ee09ec68880391a26087c985547580e6)) (q (ReplayFast.packedGroup 6 0x20ac6945093a8b234ac30f8264a0070bf43f3c03102b51c961b1826686371c943c2836d226909ae135831b1a560c0468b830b28910c6e3f3826b024a34340408129024e03049a68d1705fa344c849831b2876314413f8d2920063fc468f50039a26019c26c86fd01e643bc687431ba1261cf4135934d1a2e0bf468982ff1a360bec68a90031a3e0c6c411500384d64d3468b812505fe049c32e80e50066113c80186cca1270494686826b269a345c17f8d1b05f634541c682fd1a26086c3f380e501820454019909320e60aac0cf86410c86163c2508d20a69b511413580d1274d1f9e13580e5024a3434012802b03b607946878d1b0b62433c1848c5128ce345a2dac0c90fce16d287dc4e71a41438e68785b128d6314213cc07504f209fc68b871f18a142b668b8e3b84ee3142408c64b0d651b86012802b00ea03a44b880e709c6348a135c26b0c9b344c1b3cd1904de513413d8d111a2e4494628431b86ce3462135c1670635030e69181110216438a060c0c31a5609ac33e80c105ca00c413240c384d6030417280310cba4d3406082e50062098c13582f31a2a19441768d1705f2346c32e864d1a3e030406380c301720b9408a803106c60d141bd86b31a1614ac13285f90c421b84628832d079e348a370ccf9210234747fa8fc91c0e1bac6918d1108ba4e7a326c26b0182193469088110dc234aa408c033006242b430f864b068a38ea370c2e5018200c4131864d1a42139413582f31a2a194401983450dc1193613580c105ca00c42408811068a193468d837b21f64d366ab8264a1f700cc30f944b0a4e520c097464d868a09ac060803305f20bc46958d150c3e193471dc81b2895204606082e5063700c4131426b81820b940188263018209ac69582f31a2a459417c83df1a3509ae06082e5022a00c418d84e309da13bc2748d231a3e349c6908e3b04d60d8ca2d88111a1615544478ff71175204601880c105ca38ec135812906f6346c9a688109c771a1c18dc0c105ca00ac018807506360af468a82e71a2e1c7c62882651ac31854648d4251a510c6e01582e5004a0304019801f00620d2418d82650c37186c359431b806600ac012801f06920e2c06082e5022a00c4094852b025a342c2508d0d1a420c6c2fc861f1a3e31ec648948698f70ec463d83aa863709ac1ef8e3b1739030668982f505de346c68a839b01810ba61388d108183344c1748d1700ea00ac17280c10e3e314417a8d1b004a433c68780e721f6348c1778d1505ee34ac06380b9006600c415e900f0c9a0c6c1f4834510361b0ca40867d1a4e04a4a258d0b26a6347a060cd1305ee34ac2748d2109da347c1fd84ef1a4e009487d8d2305de34541748d1705ea346c06080bd05ca04540188683056e0af4167838b0752344468682171ac21c8436a803f286d43ee17b8d2b00ea138c87d54818c9a1acaa3fc6431a2948161a192052485351e17b85550c06351aa2cc4cf09b213546918d1f1a42023440c54439a2e0c2c1488d290c2a45dca20481185e23452004c1e900ca25c400494310dca1ba43ca871102c642042a5800d002a515c69594271a3e132c408946d0bf2510aa18c971268e3474201807708ba11d42398d1f1a52349448886172862112a004c1e900ca25c40018009000a00fc8408d110e3641e48c5879f0bf2204468f861f1a56515e26782f921150cb68c381111faa008c8908d11123251f41968d1f1a16057468c50a586024292a27d44d1a2d43be2d88c510df751ac68943cb879607ac0f08d0b1a1e05ec2e28d2487971364179808321de1bec30183ca8df7020c17984d900d225c437d50ef80d225c4382879f0f4e1b9422e85f921dd4c0e1f794589cc7190c335478185e64c0a05dc5f91cc6314405d83cba6f6344a05dc5f9099625c403480750c0634ac27783010d161b0c3208d1b079643e40738d150112086c05d8d0c87970bd40368d0b03d20db41e587810f0641e4a4080c89cc701d42d88d0f1cc60c4c69084e721e21c7c6898301289d4d762d88d0f06263484273808d00ea4d7468b810921e21a3c689944f8c0634aa7ebc10b09c201d47eb8d171cc643c48c3d47f1a2541be41a843e9faf3464890828f85023442139c27300460a3c6948fcd104b008c03d8d170b62343c69194611eb6185ca24428f84e6008c68c8fd7051e345a139c4eb0b62343c97d84470ac234941398d130c2e173c6918d2921b201d4085908321e2515a139c4eb088e15b468585670a964bec2fc807528fe348c412897104e634a4309882b1a560bdc4a691631a1a41bc68d4825a8fe348c2678d2b18fe09cc69444f78d86346a139c27304f234448928d1682db1b744ac407583b201d468991871a4625c40b688251a4e07fc10081fb1a16346c686906b05ea0db404084f7210920968c38d23104a50de62885b128b120960b691871a4625c44128d1f00ea344c071847308d211d46928d1d1a523f446e791730bf2184c2a585651a4e34ac685943705ee458c4a68d1b03f234325dbcc7f1a5105b68c38d2302da132469084cd1a4e209468f8bb7278e34925dbd1871a4605b42668d2703ea173c687416da30e348c5db8d0f289e461c691897102da2edc68794971a1607fc866549780ea344c03391871a4625c4a4b81d905ea422c84e836d04be004c8425497a30e348c4b888251a3e) (q (ReplayFast.packedGroup 6 0x1c68f860322c6346c01585b1222e0fbca288c5109ce48b487a82711a421e7468887e9059e51fc332416d888251220b2c3cd0882344c0038d1f04d6342c06081650c4234ac30191630db6346a0b2c0e5079a1104689800f1a4e001c68f826b1a16045405b8971218a348c68b852706020bec0b28d2b1a2a1c64301816c8c430f342208d1304d6342c0608115061a0c1c68d8d1503d20db487e43cd8882344c0078d27000e347c03a854b079a25c4862815b1a46345c072852706020bec2e18d2b1a2a180c4ac89510c410f361358d0b0882344c1e681dd21c51b6e17f944e879b09ac68584411a2652541358d0b018204541e686db1a56067c84246db84d6342c0608115210a001c68f84411a26180c32e800f1a4e030c6868033010602141ca8d151a42139c2cf84a10ca2189a1e6c4411a26003c69380c31a1a001c68f803301ca0f3404180851a2a3484183859f094234ac3289068879b09ac1e68d0a888311040078d27060634541858d2b0106030417e8d17218a09ac68580650612346c0f487050f5e1884072811500ea452482e4621818634340038d1f0b1e167c37f8d208883110462880c31a1a04b4019801f004a00ac018826304ca4bcc30884f79a524424a1f8d168883030c686812d025600c435982650c22324218dc4e727fd05862cf85c282b70094015807501d225c407384e11a45003e018800f1a260c6c184815b001e344c18d830904d6342c0f580071a3e15540618d0d025a04ac060811502c2426c04180851a2a34841d491650ca21aca0b0c03102c217e4132431b9a36001c68f811504d6342c18d888f0e361e7c83c800f1a2607ac2aa80650182110484d946d28a911060618d0d025a431468b82fd273a17e40b0431b801e344c8018d17218a0d8c1358d0b03d600c4133917904c5003e27b944d1a2e001c68f831b1a56180c220826b1a1607ac2aa80c1022a0584007909a89ef09aca4a8d0a8883001c68f826b1a16045417d82ff1a2a346c1b68741111d0c6ea268d1704d6342c0f580071a3e1554060811506021b8482e819f8186343401980310106021468a8d2109d2193c15e81a90941030e0cf86211a56030c689826b1a16078c04080071a3e030408a8025005601d418086e10636039c0888d2309964be484284f71a4d0c6e3108d2b04d6342c0f18081000e347c03280c1098e13a427784e30e0a34846938d230f3e0fec2aa945b087d067e1358d0b0186344ca4a8d17033e43140618d130882001c68f8025005601d426384cb01ce348c0858e3a833f43143108d2b0186344c1358d0b03c6001c68f81150066039418683071a3634541b6838d063611040cf84d10b1e348434284a08c43030c689944f0c4203940038d1f0186344c301826b1a16078c08a807505f60bfc68a8d1b0436523c1c6836d1a8e152c4118d270e7a41cc36d819e8c43001c68f80c31a26180c1358d0b0c4252540b0462184d6342c0618d13292a001c3108d1e82c3001c68f826b1a160454012802b00ea03a44b880e71a46138426e8d271b623482061c0310186058486288691a2d0586061816100621c942204161800e347c012802b00ea131c26c84d7099634ac6938d230616440c073810b28863142061c0071a3e00c4061830902c2098c1b19469088105862fc80071a3e09ac6858115004a00ac018807501d225c486280e71a46345c27084dd215e349c69083631b61030e13580310186431468b90af068a0dfa061c5f91a36030c69486110c2a05840038d1f1a56188626c844184d6342c04081e3079b0454060908482c3001c68f8d2b09b209ac68581e3010201940608115006600c41b190031a2e4314131937d0dfa1c0c0728d1520e61fa41c6819f0b1e19542508e631a41030e68d8193000e347c1358025005601d4314816106160f3426384cb0186039a1e6c26b000e064c314816106161b842fc8d0b03c6020468f806501820454012802b00ea1c0c38280c90f0a1e7c7fa87e7111e349c27780e70186116c22083fb1a4244d41e68d150716193c8b241619c421884356812e800f09ac68580070c3a24fc6288161000e0d8c0188617215e34a41488d16927f001c1b1826b1a16007c0188fd501a2098c30ed4951a2513de1b684f68a4f09ac6858025005601d429341618066058422445279eba044468d90f106da344a0b0c26b1a16030408a84c709d6139426f8d271a42348c0f5808512e24174019854b0895001e00384eb1a4e09ac68584c703d6137c6918971022a03042728d21010a4212003c01f000e348c0b08fcd18a105860b08d170066112413b8d130c2e0a446944161800e348c0198449088e00940158075127e044440c90a521f25232003c033089217e422380c112e2149c69385611a4a09cc628861d02c211cc68b87191fea424c36e86eb1a2601dc003825e8c3b00cc22381611fea1bac87794668a4f25c401984490bf2111c293854b04d6342c060811503d6133484d8081001e3434689812b0c3943be8629347052234749a78d28a12700c403a893f05fa424a0b0c26b1a1604542a58160927f09ac6858115006643bc17e82ff05f6344c68d8d15088e11242a585f9127e1d063a08958a1df09ac68580c1022a00cc012802b00ea039c40c871f01d204346918c511a1e077484090851fea020400186eb1a1a01dc095812d08ea) (ReplayFast.packedGroup 6 0x4d1a007c27302de003c1678d12801f0094007810d1a1e09cc1358d1f0222348c2b2946084d709ac3ca8025001e043468781111a4609cc2a580e902ba3144003845d099643d445d84431a5634842fc85ff1a523a4468a82ef1ec207841e642cf84d61e54012800f0222348c139854b01a20574628937b0bf2365c2b58d1f290a42ca135c025001e0444691810d1a1e09cc1358d250ac64332135c02502ba314400783671a261b940888d2301d20334065800708e609ac9a38d111a3a416410f83790eb9003e0ae8c511a2e519c139816f1a2e0094068815d001e3142139c15d18a209cc147ce5f1a2d09ce003807502e2057462882731a360dec37d427384e6347c003807502e224b41b182cf1a260a3c2fc86030bfe34ac694868f0c710a3e01280e902ba31441388d11021a343c0ef806319f23474703828f1a290b3e012810d1a1e077c1398d1f02ba31440888d2308ba001c03a8171125a0d8c074806326f634642fc8cf928ea3474690947728be1b943748d2b0efa0f1ca2b4273800e01d468c8171004a034c0ae946f18a1086e251915c804b00940b0c15d288900960ae8c511a2e0584694802506ce344c30b937a804b058410d8d290d260094285421b804a01d41398d150116086a139c29b04e6348468f815d18a2348c22e802502c234a403a83671a26244422090f10cb64e84695428fa8da42744ac4273804a01d4046821ba1e21932012cd1f02ba3144012922d076a346414382451a21009615f8161004a131c0728d2902ba31441db80bb0e6634ac69182d105b634546888219079619dc693864321f500961398d1302c234a401280bb1a56180c68f821b1a461a4c7e7421b804a09cc689815d18a2086c17d8323059e0ba210dc97102c234a401280bb1a5609cc68986031a3e17e47618d2109aa021417b815d18a2345410d828f1a3a0ff47e8844b25f648b469382bf0f0217148638d251a663dd2147c4d508d20fe43dd40bb8d1e4b1a012c2731a2617e40b08d29004a1a3c3498319063a34ac69182f70c06347c4b8807528b205746288063051e3b0c2758d211a4e02149818d1b03da032438287830f0e0f24333907b0716190498a8d14804b0584694802519e24f6c193402582c209cc6898315004a348c69483031a3e02ec69393030d910c0e2fc8075051e13ac90684ed1a550a3e038828f01cd00962fc8075004a34ac3018d1f09be2064147c02f089109ce2fc815d26f631420b0d19902bb13dc1968d230b62343c1398d2b02ba347c63f8825219905761398d2b065a348c2d88d0f0626348427483031a1601d4147854b0aaa349c0ae808102c234320aec15d1a2e4e541818d0b00ca16c468781dd065a348c4b884cb211641e414785551a4e152c1398d2b0626348427480751a32170c2cf86c320d6209c68d428f8b62343c1818d0b065a348c4b8815d1a2e4e5426581dd106a0a3c96b82511e66114400a83631a3a11143a885f901a209a430e428f82ba345c9ca83031a160cb469184cb0b62343c0ee8971106a09cc69583131a4213a404180111a2a1114183864f0bf21a2c9ae90cc84e7057468b832d1a4616c4687827328c2347c1968d23051e5122139c32d1a4616c468782732199057608491251faa3464688802302ba347ca3e942882bb0c0c0ae8d0a865b0cb41e7810b1faa008ca3e9186879f4e548628629004a34ac1818d0b0b62343c7eb8d2709b6077468f8fcd0aaa008402988351a3a50d41fb8d13088a17e43929488865b0cb468b4303879e0c0c69143cf82fa34942d88d0f1fae171c69343038b62518c687428f8b62343c1898d2102fa342c68c830321120f3c68b828f1a3a113c2fc828128b90a3e035800700a64c2c10f828e889f132c228913e879f44940ae8d10860734640be8d0b0b62343c1898d21011a01a403a8303089e345c38f8109224a24647c38d110bf24ebc1e78d1a889f1cd42d88d0f02fa342c0ee84cb00d225c400382ed2116081c2e58081036a3fec6934163a6f613ac68b85fd089e152c2b6942f1a1643bc372871102c50c0e4b8830906060c2c68d8d151a5607a4041945682c7099c13283630612058c0f48d1a8bfb3d6c692847312e200d41fa83fd080a347469084c9231a4b6c68a87bb1a550a4e14982871a52344430a918a879b1d2c693426b807e4fdc6878283021a345a012c26b021631441e68024833f043c0cf452787fa31fa220c30b0c2a236a1e6c11104d734a40cfc68d09c6142a0b6c2fd1a3205b468f82650bf201d46b08d2b28b233e44b880f31a46343c1f78733052634a20b6c2fd1a3220846949109052631420b2c4630bf9056e0f0913c8187044485240c198a2030403786fa8183030c03a80c10602440a061c007005a0074017808d21b2348469484d11a3e184c71940c198a2009668b82772886344a007cfe72881001e01980071a3e030c686812b025a003c26384d909ae13446958d271a42167c40884a0801f05b469584411a26003c69380250056030468785b1266a42b2060c16502da34ac0cf800f1a4e056c1e6826b1a16030408a922282db003c693816502b60f340618d0d000e347c1358d0b01820454012802b00ea05b468b91111a46149c68781dd19c6314438f84e71a42021482e452782ca003c6938025018634340b68d172222348c1e6826b1a161104689815b0182)))) (q (q (ReplayFast.packedGroup 6 0x50e20d8c12b0361349e2c3844709d637dc3624151828e054401b4d258426061a676c16719d9348e0ed93229a43116ca0b4d1f89225032688cd11209d343613b8d0c92bf13444af48b9822222e2498c4cb126115ae1bd856a85af0b5c81d4d1d8bc23bf2125c2250495346e075938c9a33153488048b5836e22d2220c1cf0881110e0e284429a2f01fc69d41b383ee06ca68ac10527d531c61108c709a2701ac9a24347822e4392113c227068d3446795929c9a1f0f5c8fc4d0d861e44aa685c5bd23b133d61fe84070a8d338e26f8ffe996b3fb466884c0993f04046e44c919b3e24cc65f4831820220c210fc59f043d322602d903c990f12e4746903913212b2e17e91168237078c08d4ac984160fca562c2c327352afe1d983bf26212ac602c83ff097210b2541c59f0e85058e0b18dab08c211642298ce882c7058c541846d08ca33ca541cf9908e6339a0b1c1631f3521d643a8f7684d30c241344a6782a6031a3d2c7a51f6d28662d481cd0981182e317860a913b18c435c843b0bae096c304489b95062b2455f8acb095e2b1444d86b51561226e44d889d1432299c642c6bd18a33e4454ac68f2769286655883b7158a175c50c825b0c5a3e143f687f90c1210ec54a4ab1a3262ac25dbc6751f2125c62dd8dec8c171ae421d860a92c34e2c08e854292a3175c941493f8bae18ac302492d8c5e096c790416382c63eb248cc51d0f62455a488c13b0a7106fe09d81be91bb17c46cc879c9173138ca1e488f8b7a1b12434c0e7106b16ec2d945b98b720682413c67d1aad2096a3882e290434f7c34e481180ba37623f3cde11c891ef61c390aa8f77503c1a7479d86660d523c3cdb91e451e0e1bf838106124e723b0ceeb071a3c023a2c23f24d51d0682492da8e7b16dc45c47258b6e1be6291897c808f011c20f86f901311c2612087ef0ec24fe42f843cd8af647da13ec27d07991bfe74a8ebd06da37ca37dc4cb19c51b862eb86b50d551b6e1998e128cef4ccc9dd88d88ce718549b846718d0e1b12332c1ab036207ec2d1400789aa001a326c08f05864c62310c34f088d187e18490c28c3b2a44544841b1515186602e911a8bff04ec4b045fd80b2446a2d8c66f1f2116868a086c88ad707f418483e889ef046438444ed89a642c2263c1f3042603441f4448f883649da227c33911ba4a92221c11f03de06b2220c101084f015405643cf869e112a13ecea304fa32d21e6cea3196a09ec1378c9e879700d415a82bb060e256a174c23f05d20d5a1e3c4951ac90de6319933e86eb0dd41bc8c8904e239da1bcc28304da321a1bace6d190a09dc73543678752366a196c031003e091a18cc201209d0c5633786c6862719cc338430d883617ba181c4270a8d0bbe19c814f06c10ba66cc85f285b71d148db42cf80b601440c642938672411a147cf671e720e347304289847e10e213cc4c509820ffc2504273811a01bc185921284d7137425b849c84bf0234273910e804b00946bf8d69058235e210fc1fb24fd05b60fd905082c736ac2348cf482c30ee41d681aa82bb0ccc12093d9054a40340dd8354818f161c71640c18e1604fa03ac4950cb100fe08280aa804f0c3488e4025804a3cc41628eb8804b0b1c1618eae801f07e498e400d896e3a3c01191fc80130bf49bb8322800f0fe48504005891e355a001c15d18a21bec001815d18a2001468d82eb05f2345c69582931a31001600180c702ba314400280070511000e0068d1702ba314413b8d13001a345c001815d18a20024a20400d8006003468f802501a603440658075022251646918d2b0992003c6908d13080a09e45db400f801a347c0ae8c51099a133c6938d2b0c3e058a006c15d0996136426b8d231a5603046934009843e0094068815d18a209940048d17052234a46f386150b42347a004c02501a201d408894591a4634ac265861f1a3d001e012821f019a032c0ae8c51000e0dd468c875d051a34740b68d168007009406680cb02ba3144003800306ce344c00283751a320a341438d171a22087c135816d1a3900160078d0b004a03a4068815d18a2098c134905b1a220a0c1458d171a52044408686171a46343c68f802719c5000e0078d0b004a03a4069815d18a2018c68d81e90012345c0888d230006344c1b68271000a3442001c0091a2e000c68d815d18a24164688803f004a003c68581111a4607a40748063215e4df41148d1528da1ba4a18400980060574628828304ee0024688821f1a25002601280d102ba314413b82631a25000e68d825f1a2600240018d1d000e020c68a8227010a348401280cd26ce34440ae87bd18a1000e004800d00060d8c0078d0b03d20094074815d18a2058468b81111a4611a4832807680130d8c0078d0b03d20094074815d18a2018c3d3908b0e6241e4004800f1a1607a401280e902ba3144031800700ea348c30c81111a1e345c83a8d351a1a51ec983400982ba3144004828e84d7087c3ae4009804a03a40ae8c5100c6003c68581e9211641e41b1800700ea04346879075001234341a094791b41097e1b1800f1a16346c0f4802501d2034c0ae8c5100c609c413b8d111a2e0444691800584d61e9c84590850dca42740028013268e01dc12f8d1d08ba17e47e88d1e84d700940888d23001e342c074815d18a2020c0068d152102381c7fa8d1d0dd6) (ReplayFast.packedGroup 6 0x6e46e04d59800606dc6ac4e5d8c863d126a5c089234d34de6a581bd036e34da164c75b0591357e9d18bf885830b046af4e0b88aa4fd26eecfa71f6211447d94911922204ec6bc4dd98d7e304a6b3c05128a5004696b801120dd350e03f80851a85301e2cd84e726012ff619c837e9393145c5c049c580660c424dec6b3131714ac294803692df010c0dd90b692b304341f783288247048c72246e1847e48643704885a39222144e284af139122168c989bf06e226f435f89b90d6a10ec4e18631110a10642eb87c70fe61e8c3ff85f308f609c43044885937a16244dc91cb137d215e61d857b18512126045906c874f07e41d38da890472eec5fe8419180d1d3e7568d6705863ada36ec5d7047e3762279c39d12dd0d661b5885684bb1a6444286c483b3014c21841b18a4615c20cbc5e7092e196a0acc4cf23ad00266ed834d075e0ef40048c6f1cba04641dd83b5032e38740ac8d87008606ec09e87070e3a076412e8f3506b23d1c17f84f306463a2407481b086b3010c07782c30db907660dd81191eca3cbc79a91f921ed065e1da83bb077a0ebc0048c6f1cba0d346ed8197006200cc093836102b2361c0dd8043023204f4383871d03b23d1c88288231e6a07f47978f6483b306ec08c8043027a1c2c37987070e3a03bc36e80990586128c79a8fc121ee403c1838f091eca3e3c03381e51b3a136c26a8d9f1f163e042c7936a832f0ed41de83af001231bc72e8ddb032e06dc0dd8e891b0e07c48a14197876a0ef442483b50776376c1de83af001231bc72e8119069a0d641b081591b0e010c3a7813d0dba1c1c385871d12b203840ec81fd21ee065c7b2838d1e6925660b888231e8e0b0c79a822121ee403c1838f651f1e07946ce84db09b23e2c2b68f769047441479a8f2f21223d921acc3b50776376c1de83af001231bc72e8119069a0d6419e8ec5009204f4383871d1046361c8518cd905063d1c9888f351e5e3d940fe90909047376c1a683bd075e00246378e5d02323b14024813d0e161bcc1dd874f1e561b723a7c0ed01d633640bc8e888dbb04640dd916e80131b747a380091e420ef41dd913921463b141418cd88dbb00240438f21077a0ebc84a8e1d07760ed4793801b21d60db636393350d91002679083bd075e376c6c380091d8a0d841dd83b5067e0cf49b28e5d03760db47a393111e6a0b144c5436d9bb6361c79083bd075e00241b0833f26ca39740dd86b10776382c1a68efc80130eec6ed8d8700863c847058117075e3cc47a39105021a002479a8f091ae23d941b6874f0e261c646ee86dd07ea25642fc83b5245a0c8c18084491f1e208c7bb4d7183e60fbc17f8d7107d13cc66ed8d87008601fc70583af069a03bc79882211f8243dc80783071e1203841728f651f1e07a41b68f331cba06ec08b916920e93cce6ed8e0b022e0ef41d781af210a135426d8f329e63361c6ed8f21077a0ebc1a68f351e6206ec72e832d26c93cce7c5859f1f013cc616180ef1bb6010c705811722dd3cae1d78ec506c2444c162833d1e8e4c4479a4159877a015c0ac80aa9e43376c7058e89069a3c84a038d869e43077408b8043037a03b48314159877a04047448ddb01fe336401e80e9075e0d340ac8e0b18de397408c81b70363076c8314159820203fc0ac818681b736a40d880db1a3e4b8278acff702353bf608b80ef008604f4383870b0e221bcc04b82c31e6a3f049c88f090e9e3d9275cc08305ce422a3a3c1110a150a663a382989337106c4cd830c9067130441984bc9d4704ec288841b251d3a469dc85c288f315f4805936308f1354e31585d71aa539b631086269bb318b42f947d58afe145c2d787d496570edc1df89ca8fc715e40c545ef81de41720dfcdd9076e0efc3f181bf076217bc5cf89c117362cac8258b8102762e642eb823f0e5f18b446e45efa3260edc5d39193076e2dc40df83b723262eac2eb8bb1077e1cbc73682bf1fba06545c58907121637643f1862b27c23a3c20785ef0fda1dcc85483c30d8e0c549dd91ad0cba2ebc46c88df16fa14042e84e8f8a36161c2a04e6d9396412c4de472f8fc60efc1db82bf1cda1cbc8c989ca8e5f04ec81987c10f9640943978e7723263f7273bc195208617349274e6d8af21afc7364e3b832a38ec99e85c725361d7a736c52f076e4b42735d19720651f8e8c98e6a8ba3028c13c41bf87760edc8c981bf150d0e4e0fd81ae837f0efc6ec91931cda0eec1db82bf1fba2e7c19981951cee50b45c587e307260f0c8d6924f0fbe1f943e2872f206617440df47e38eea1de43e2872d0fc640cc0df85c7249d39de1db9193057e3f747368dd9173e0654199851b1762413c4678ba7078616b4854902d0eea1a948024e6d876e0efc4e591df0c662722735c3bb076e2a1a731c1072105398604382e29cbf00cc01181569c77065499e9017037d38ce0ca85131c4340a49c34e139fa64c042b94e0780be439a6f9cf152065379e81a90a89bb30ec41df80929b731abc3c14db19b5240640d5428986660a226b0c3330871024e29185b728123a146b08dab0b4613a463780929b57148c2db8e8518de15c26d0d38328150bd617a82f11dd535fe29c91970f3935e68cb83549ac3148c2db8e850d921acc0fc8da89a8f22cc69dc56318de3b6a69ac66f281134ce35891be9a5716fc85e4d29824e)) (q (ReplayFast.packedGroup 6 0xda41c88c1327c224ac33b850106421a64212c6350d390e465f286a116e219ac5a183b517da292454c842504820e42350c3b916e119ae1db8b708cb70f0c85446358cea18ea15ec2bd275a0c14363455b8bc24cb21b4cbcd16de2fe45f18b41076e1afc8c986350af22f6457c85af0d720ed454b83b913b20654719813b0ab60da46f94635a3260f54946851981c2033c1939368872339ac3ce438d9fda4cb2164c2c9236d085e5fa93bd17e100661c6821707221b8c00c8bbd16662ecc5dc85d90d7a18a41db865b1481006610b838d07221b8c28c8bc5166a2f1c5e585d90c6a1af445b8f910c5218cc2d6865d17923e2435080188c6b2bbc31a86458a2e464c5e146358036121448a86350c89146600d8217071a0e44371924b08521ce4335891d190a006c28c866b17c2176448e841b15e612bc5ef85fb0c5a096c4bc850f0a221fb49ad8bd10ff23c649f086772506034432191bf1dd919ae33586bd0d7e18a42bc83b724d608f4522473997ba2cec5f48513090a1ce42d692210bb618d47c48fdf15e91ce646788b717ce2bd431ac5db0c691b8e33783150d8a0dbc1db838e87230e445b042c985921fda1c7c305115e0e3c9c8439187222d8a322c379179118d619b86b70ffa1ce4401920e8723085c1c68b6907222d9c3358b6c8bf7175c19b86b7238e485c9f84519967219ac59f4391883619bc20e9253062a1b1431483c304020dbc14d830507d214642fd87ed0fea1dcc3e483910d7e1aa42bc85328bf7106c18689790bee175411f86530c6a2a4a28ccb39167a4a4c4bc436f9aca0dbc43e4217842e2f0220ed04f0cea17849db8fd3071e4f12209c88110721a5210bc38d16862dc45f682170cea233c8278f9107ae104c5f28bcf119e16b433a851317ee12142ca85930c521f849a888051155104e2f093b727723f4c4598498842f2f945f688c10bf62f3a00ccbcb0bb2121448789130cba22843228413083a200c3f587f11e4a181430382170dc6145c28c80190f3e10fc26b88df032a0ee44e746e38dc63e222fdc51317ee2fcc2ec85950c52230c32e85fb1f224d4457d8a49066e46a48d748c38bb212147c486450b5a200c45b8afb066e1adc3fe48c1979e16c420d851317e62bec2eb83370d6e377c9f848b3806a48da455d1af14912286242887290db006c33786951102468c3628f5d062920e600d93248c6b0ce41c786b2871b2efc5f18beb0c6a0e343358bcc8dc71ff42d68337116e2bba335c4850836144c2ca86290d8215e439f87c70f822014812864524c6164a1c6c38d17e918d65e08bcd071a2fb45f18bf51abe1656242841b0dc6498c439438d871a165431a885c8b2b0e342ca86358cfa178436286c70402366c83386b28b2b2f045e6838d0c6a4e940c9842917da106c5f18bf112f21fd43e487ed204a144c39f85950b8a140c7d2438d871a0e3c413885d17f116ce0189278871f4c0460385b2871b0e347e98bf921c21264206838f10b9196e1da83b915122734300c241027623721c7c6b30cfa189c9e086c6871b21b41c68bbf1eae0e3c5f18f5717d62f3420d8a4717e2230c2bc873f09072a943e3438f877619642ea81bf077e2efc5f58bcd16822fc44ec8a9717b20ccc35a8ea2871b21b45e08f5708522f8c9d2863517da2f34320851308363cf441c8e671f42120c5a1838d071e3e54361865b1f5617542f382f327e24bec7ce86010cd64e3a436c86d0d8e45f434282b5076e2dba335d2390cd521b614d83c327220edc1dd8827037e2f8c5f58bcd0a261b4e5928a7516d61b4c5b248399f523e842c88e668dff1abc36186548def02cc43680550a8d0ca698981030651068e0d183a926e5068e24a86c30cad01d64be81a30d5a125403a93970b4d1b7e5e792b117d915de00d86f6884b4f8c5e7436f8bce4daa1acc5b7281236ac69d867d1165095e0d085a081bf10942a040cd8bc24ef43618d5700e3301c7f693c480df115c78d406d8dfe0d646f88df480d70fdc20f40619cde3b1c2e58ec480530cdc12b83c506dd006e030857701be0334037806d0036142c4c286df1cca16b42e685c911821b2401483ef1bde0dac73e4029803615dc0308e651182261436f85c901be0334285806f00da231477c836b1c09006e45080610dbe17242d688ab00e201ac014801b0d7a0dc421786c510721a3c66488c580de01ac14688e4914315dc0308e65118a0e1c1da88a091f3025416648ab80c215dc037806b1252249c36f8e650d7a16b42e488ab0c661b1449188390d1e096c658828d1df1018695b80610aee01bc36f85ad0b92249c3628e650d7a233c41c88ab2586248a478c62d1efd23a605b80768aef15dc48148e584ea32c2454c2751925201e7608e950c063b2a2bbc8e52552241c038806f00da00a400d86df0d7e1af42d6863311f223f42c588e9085e106447888a91c223bd42bb880691e301c4037825b1e2e10ec2c488f0907f178441f4f318fda1fdc3b9875b0ed20572795c51d1f7d3c9e63791d31ec53c8628b94189bbf377c622863117e5377e317862d17d933de67b8d0326be3eba6b8d1251ae2061a699c6530cb20c1c9cc4d21860a34ca67bcddf1a4233da77ec107030a1d442a44eb7a59a14f46444ead87ce4eea33bc67726661b1a744c3df06293706253880e9b4f08043624d379a6e369a6accd590376) (q (ReplayFast.packedGroup 6 0xf448f891da91bf2d8c5b7801916d2239c5b891c911be29d41d9837913722dac09d823f0c5a3c943fa87f70f921da474548df875e006200dc01b1d6d212600d884891b3006c6a548cb803626f2462c01b1315230e00d8c8886db006c1b648c180362b2a0a8c01b02a122ce00d8cec9043006c410425f8036097a456c01b19b922ae00d92a686f3006c1bc444f8036113a189c01b062519de00d8676914f006c83f475d80361d72447c01b26cd030e00d80c2804f006c0134869803650ca40ac01b2769200e00d8e288ffb006c99947e180364cda3e5c01b20f91ef600d933a8f33006c46c478780364cd2104c01b04111cf600d930a8e77006c970472f80364b7a1a4c01b06911b4e00d8a3a8c3b006c45345fb803643e2286c01b20ed120e00d90ce886b006c47f43cd803637e21b4c01b1b7d0ac600d8f5884af006c7ae4217803640520aec01b1fd1039e00d80e6806f006c01b40cd8cde0ac4066414b8c5234446ef40cd86de1b12049c5e724b9006612b821702ba024c8c98019139e2f1c1b483b5151612bc5e4862d0bae08fc2f887f70ed2429c1c383b715de290c2d88f31179500660a5821702ba024c12b83690032033425783cd076e0ed4241843515e22f5c5ea8a8d0c5a4f2a21ac43513ae2a4c57b813b0f79120e00d86bd1f22448c54a44358d6a175c288862d086a0ccc11f9096886b175c5088a5d1f0a0cdc7f543cd842e05740498257095e03340a583cd13a22f5c5da841b076a481c54643cd8a22033410b815d0126052c1b4857b086a0f345f78bbb15ee176420d8337252910d600d86bd1f2218a434793b5121a499c49243cd8296024c1da83cc819b095c00c821702ba024c0a583690b62494c3008315019a0ed431486bf0af210d42eb83cd13a22ed4546813b133510d654989d70da62eea1e6c51106d2175c35a83cd066623c48e3841b15d90f360ae83690c3a17ec52e414b84ae2f4c049821702ba0da40a58be924421ad42ed83b50869052e10b809304ae0da42d883b515ea2a4470687bc81272d8c12b8217003214345b4836904ae085c00c815d079a120c2578b650af614445b68b6b0bb21ad431691d5081e024c51782a5047a3e143f687f710021d6c32482cb0902052a049c3bb0126474453a4483842e05745b483cd095e2d942bd851116c22db45b5862d24cd0f3600d8b6906d2095c10b801902ba468c300837916ca1cbc5178b6116d6120c1e6472f8af60eec5b089b914ea1b4e20d813b047e35fa21ac51115223834199878684af095c1dc8b6284af0ee410b815d00320efc1b48b69086a0ef436985230b6e233c39e82568da7006c51788e716ca2db453a83790a221764152833316d61b4c35a83c30e761b1c4029296886b006c00c8369042e05745b483bf234634d41de872506f22d8453a8b6516d645d420d83330a221ad42eb91c682bb2f3c00c82170d42143400c8217086a1a843008b71076a0da45f68bdb17ee276c54c813b1e461f1c3e087cb0eb21dcc3b4815d076e2922300c01b0cde468c1e386010e4a223c15788ff205e21a2392c66f092a0f1c45786e3860a0c5221acbcf042e006435084350a1b16dc467830c886b1b8c3508b71042e0da45f6850d07aa0ed48278a99066610d2371c6a116e210a410b80190cde34d4609858d076e1b845e086df1492276c04a8d908dc33a5c05881030d31191641385e1279914365ed8bf70a1a2bec28885d90f920cdc35c88148c03006c07280d301c621a2286cbc1079a2f6a21acbc117b62fcc4ed86b50bae3a8a186cd471b55085e5e68019042e2fe41b48b6f076e0c345f589d9148e496421a8bf50bb21af431483b50c022a5a21ac4950e4a20d44138bd9076a10d45f88511152e103c2eb86b525c510d624a92450a190c361dc8b6e812726e41dd8a75012604ec7918b64842f2f345fc8019042e16dc5f586bf0d7a15e43148bbf0b5a106c91787cf17b214448fb92670f8e2fd43f9830d12f2175434f8bf10cfa10d436393c5180e209a10bcbf923262fac5fc86bf0af21af43148bbf17b2106c28891f70f8e1fcc10b43918e2a169a10bd26712f2085a1b4c01b0032232c59d8b3516862d0459283b9076e0ed41bc89b3145629bc59e813b1f0a1fd43e48f2301262cda00cc01b00320da41c886e107721f8414f83790dc61cbc5e28bc7139e2bbc5e486450f311cbe371801906d20e4437087e1076a1cbc3fe46e38dc62cd23f0c01b0b621af41ea88b71f224a0433d868d0d1e0fcc96582788e5f006c1dc829f06f21f844e98a8f17be08fc09d85d70e5d1f861dc87e10a26200c3cc8a93070e1fc609d87f08fc3006c1dc89a3115a0de43f08af69007266447889d68ffb006c1dc8bdd12422a444ea8e0d0d7a1fc41c38c5115e91fc671d8df28fc3464c1db8af1144242e49378f848dc7006c1b483910dc2232c59d8b3906f2144c59e83b514de23c46428ace8dc32d8c1c883690dc61f845928b670036144c5b488e714ea26e41bc813b06662dac8c986e116c91f86371839106d22c945b386bd0c662da45b589b923262d9485c87df0fd63e141dd8a2e8f33175c19b86b704b618b446b92630f311b8e1c88369077a0efc5928b6916ce006c53a8a2f04821b8c1bc86750c661ce698b86968dc70ccc28986bd232618a45b58b650c6b175c8e78f2487232f3c00d8b710032) (ReplayFast.packedGroup 6 0x2f5e0b881868c0b0d3c7f7926c8927175c3028edf0be10f2e1e5849292cb179c4b2445b88b6409c5eb8fa508b23e7222dcddd1c163e8c22d8f9a97af11942298fae86d721d41b5806e966f2cdc5eb8c1e8cb319645e0865297af105420c8c08966f105c20c8bfe889311246f58ec301ca256a4b2d2e50ca5125e01984972815255630a86548af725542bd89648927124c32c485ba28a203213dc27b10b6211c1468b368e8f491c3a34bd58c7a09f25a1cbd5050e2d0a5eacc9d04de32c25e3cbc710e92f4622b8ed4915b22b43134bbf875e35c217ec2fd1b2d09c61388948964b017c5da447197a22efc23b846b08e233a2579d2f71f263de459245258bc2149240dcc5b1292115c69f800315e606e46d645259036149401b4bd388d211747a84af39b76115c6de474f98b21d3c234845d15e63d423a7cc5919920a0c3a74bd1977e2f4423684651a052f4667784731f492f36019842e977f2efc5e6846708d2341a5e6cd0108de3eca24ec49d24be37b2350c66d0d42389a5e5c6730d3109c669b827114e92f0e5e18ca686d70dac59acc73166a31e463a4bc780de09d459e8cc5199211446614bc59c4e18ea5e1cf0508ba3c225e0c30705692efe7d38fa308ea33aa5dec05d085d2eee2148162967f3b0422e8ec495db3a546b582c51dd509ee13d827504ee2bb213dc27b1e5a39747a6427b84f62cfa5dcccdb177209d413d8cca977332cc1468efa96833d0c7a08457198101be0378b4096cb2cf45b24bb5a54210ba5c6c6bd0b192db66ba8d8d0c86364a5b5ca4300312d9e146828704f63a4a5b2cb4104de2d8664c8c9d08a2325a5a0cb4119612d0e13d8e9e90df21bc8db4b41995611446564b3f998e333c3218cb8967b09ec037c06f08d2117478b406f80de3c7a59dc03d0076000a42dcee910b63bda59cccc308a2331259bcca3195d290e5218cf6966b11a422b8e18964b3e4c7b84af385063b3a520ca41164921d643a8af31aaa3362599c61127892c9666f8f8d08ba3df257ccf3f220e1b1257bc7f90f812bd627c8c0c95e732a42288cd292f7106493491ca88f3105421d84788e5f0d0468f872e8b7325ec2dc46a58d4a14da578c4350d312bbe9d68a9b0d8d2bb666b8ce10c8632ea56bc9e513d610ec4e749c9971a2722567c51d25ea3622565c05b1c01245611f91f48b8308fc11e8a0e87bb170448a41498d6205221c2c3dd0709241e1e8890692df03c44b74ac581d62b12205c4e708151bee07986fa92b30bfc4ac4aa58102350a54dc3a51a410dde1bb8d28952f147c9514a9583fa4baa0acc2ed02b12a4e0f29136868f00f41a3464d861e1932495c0f928e51cee19c92fe867b038c4954149867a0524181873a939327245bf45bf8d8e16fc3fe4a91866e4f5a547c211030d2a36270933095170cc456b4a89834e16a253acd512766318471145b98b7216dc2d04a6f87c64eea524c6a50be9291e09d8e2a948b15e481b4a439b6a3754673846719e529069738cd908c63dda0a8c151018d28ee19986aa945f43643148d10945703848f74a2187ce436a509c69510721a5a508c3e52555276e07080cf064d276613292db14250f4e1e9816b82d60e0a4ebc69d13ab140427f80e693a7034c071821293a316f436444138cde104a4e6c0350046091a4cdd327273916e629185b892b722bc32b492b9cd24e246c448df8a3a235ea05811f0b5122ae28e86b28c4b0f94073415587b60f74073414982aa0522311c4c10b46027c46245e38c4a188c27585e28bfb12f42fe84c08eab14743aa47b18402039a3b7c8b709de3e420a4c149006d1d5e1a293288d131a2434380e68eab1ec48a346ab8a2204ec6bc85348a4b149445546a1a6fa188a340c67f0d02039a335c2a51335192618a83d707b219bc1ac83eb10d10e161a081ff03f631ec1c24397869e20aa1c7c66f062a248c362436f8cde0e3c18a414b8b7a1b240fc8d88803300641b8814a8597170c2d0414b96e20eb45f6892b16e2256c00c8b430cd6292435089db076a2a6446f82cb06de2fdc2ec8f31029617c21b7c9db168624ac33785b10c022bec5f2819506b219dc5ed85af0a2e1aac1e18e2086b30c8481742cb96860ccc4ed8a49178202541658bf70cde0dbc5f2851d06b20e345f985d715361d5c3d9900d059a0a6c1878d650d321204908436f8b622bec5a1858f06dd0b2e19980950bb20a9416589cd0eaa0e5c4008193032a19245f284810edd0dbe20e836f17e62f6c2eb86b70b5e145c46b49cd8bb21dd43bb87eb0eb220142fa900d09521922355d04f17e6175c19b86b90a2e235c35585ad0d962fda1b7c66f0a360c54362939106dd26f6440841d0c750e3633785e1071a4eda355c5d9054a1aaa4dcc63b0d3926ce45b89710b7a085c40a499b890a145c0ca91e70b31266646783191d21262e33786948d57468435549858b6e1b221c7c38f06dd256e00c837117f124a63f688012509247633e891c924f12041528e1a924b3a74a054923840247bc1f4430d8b6e0c3248ec95b088e4f0a48ac5bf01cd244e1f7836c921b243448984a7094a3602489cf6b09563612486cd871f0212a47b6490787aa02443fe490386560b8a47fc72f0701237e46f8a98801f168400786c891fb503c31048f18d5a1ac473648df8482292200cc019075a237a33bd3e10ced239e3cc86c691cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32a63b788b71442170a651c481106524fe32e893e993b10ec76b46818d02195264bd12d2106042c262422b84560632649c3e713a9323682b838095e327545784c899422233c33a904f0402275434c843505be139c2604c798cde465418a86c5040227520b5c3e702d531d61ef8fe098e7022c73046a19bbe17843504c6d871a18ea189c3130d2930e68f690509827276c1f946718b7619c25fac03523c901d6337860118a61ab403a831497c30a6c32a4bc99e6246da577c40f18112a2e1998a8a952f118400c4a45837e0f0229bc41b0a6d26e6713937d0c8926066a98a3892a34b548268264929f105c36d4937882e2f22496c5d7125924563168950892f147424b422d845a2bba28fc3871229036e19d80da88171ab420540df8a3e037a48cc37102911bfe5228c128c47032c311464987aa0df21d2d1a30c91068e1d286fe80eb068c03a48a182fe3bf206dc08901b51f8610883f28f6b0a948c0473b9b32251239cc41700311b2e64a84571d811966a078d2c8bfb301c329458198da2fd464c45778d5a36e22b9d04d25aa4c9c9a58572891f343c15c443387a20af2167c7b5243d0a4e0c8818d03e205c2115c751020e062a0b1d0d9130224dc247894e82930ebc0a48c3902c608ac1dd829304c20ce494f88cf27c205bc53384330e72443430882cf0aba3d52219c675076a38741778577152d08ae0a4816318724f840b7829314ce284419c8a210e76463446d87830456148c43e8d2f086615ae28085fc886705241da8c3902c6299c149873b1fb20ce40b787831c3a0eec8c6822b10fa148c098850f174e16045be8b8b175e2e7c24784330c5a295a0b1c3bb187215ac33a814914220ce451086cb139a19644b88919003248cc223858d240a091c00e814f00a2039c0c8810f02c51ce61da87388d9730e42b5867502920ed419c8e1d05de054c0a2865912e21884902844f0aef032c98b8577261919660a48339187215ac1da8a21119e2844630456b8776377c36581490672273432c84110a1e0ed42b5891918262e2c5d78ba7117e006232cc7e102920ed461c856b0d960cb419c8a110cb227941af8051204606423f0c56b0d9624642c646cb82920ce461c856b12e249b45088a210d961f8446d8c790c7631ca3f0c149067230e42b58e1d0d9625c4936838102ea2f8232cc66f0cb20744329859b0d651b2e0a48e1d02a616322b5cc3902920ed419c856b065a27343f0852d0d9610423f0cc75187215ac0a48339142243dc51083b502a6150c356887d18c215243628ded00be49f4123802d01ce1f84829871f13711f862a4805f048e00b432e840f0322408c89c87e11e921a743148ba711422df263acc390ad6052419c8a1122ee0e044e6832d14420ed40be8c610d8a19bca2584110a5a18ec63a8c8d21ad15ae0a48c3914220ce451083b51c3a15ac1c0817702ea31846f6926d17c331e431d8be098f3052419c8e1d02a61862579caf30d1a058a227c8c5089d31ce5f0810b18e515ae70e8153076a31e42b586c725b632162d9904898f30ce45fe87830b664bf263ac17d0a762daa39cc6750e723442089c68f0225240e04580870196035c4814c7388b60062312c3e70c49318662c85c3064603644344c59819e4922628c3e70d8d30262c38e5a97eb31b46f18cac82930ebc0a441138d1a044c3cc46458cde19125e9d02303ad2a5e0a2814f006d24a649491b68823088c20849ef87f6432c4af45958d0a1a0c0734149877a0522219c433181116065a28b5b16922d445ab859516b905260a483b50b0216dc36485a103f23b6a2c0cc390b02233c2d68149209e299c1e18b8b13962cc45758e33173d16064f7814914ce2e2c5d380191bbe16045fa49ef98722f8c18a89ef060a389a4f7cc3917c60c5417f89e58c762202496c6b704b618b49aa8f84904f45f415e46e387ae4d020a4c3bb0291178e33e8827277a1b1c27383d90b850cf64f789e50a2e279a0a4c3b5029224b45d888cf209e19d4371861f1c4e2e2c2f18629174e304c00c8baf117e14445cb4149876a2f4c61c892d209e0244467820107d203942e1891902a60cf454b814906c12f4e1da892d17a61b8c7134bd3925a18fc5e94c39876a2ec24f7c5130a2227ba611cc2316261ad458f4c238d6e1ae461c45958c5a1652604c23d18122fb2219c433235d30267c28c22925b0ed44968bb097ff099c9be822b10f92f76088850492cb4104410492d803218ec9e9896515d62eac5cb843b12591b2e31d866f11021a5491686d7022213d43654bd397ba347259cccc917a62ce25fbd1e31e452fd65cf923f175d06962de81a525911b8e5f586e317c519668d185e90cb12cde01080aa892710ec24946df966e1b7a5f1c66f17c60c525eccbd9188d0cf628e833d1cd1248e36289230d8d2fc669f8daf00052fbe5be841b17152fb62fa90d50bae312a450cb9f11422eba5f5cfc3049a1b1a32bc6550cae179c24c4be9835e2f9e0fc8db6834316f40d04be58d8e2f8e86186c497c32bcc00c437b86f6063a5efc415083227822bbc02f085e4caa1e5c577079600da365c5c30d9519662bb80371a5a19625eec67d277a187c363436f8cde0dbc362433d867a36824b2d10727561a52224cec3089200d44b24bdba5b23aaa5eccb57054a295224fc4c50986524c08588a6867b127c9ba833d1d39) (ReplayFast.packedGroup 6 0x17c01b416180320584138813514fd09c635f857923260dc435e8135048a2e945c78a37170612bc508823b15f22e8435a843b04e23acc36b9023245a1a4c38f8e711daa32642e58469203909c613a828d1d3632648c6912d1d520b0c6b14161826a1af435f8343095e091428c83b91f220f54344861504221d5c1c183f302c205dc0be810304e227fa1c4c5e11f8225521bfc05102fa23fa1bdcb3905020a345b0426f9a6e09bc53a43438ae62172181c30304c90cae4ea84c4860716cc9ce42c996ce319a0b1c17b070504d609a8149026a058c452890b075a238c11f90d9059204d44c3816285930edc43d85b106fe260a115c3331e4105be36f84291da5058e0b186310031058e09a82c9150e0cac1d883bf026a0b240b1832b06862ebc2ec830302de04d4598823f11ba04c4a16858704563022181c1350592058c1958343175e17644e58b9706f62e7c4b88b31047e2374098942d1cd2373c181938312490c0e5b8851d1a3e0c0c644872f175618ec2088c9c86f72cc411f90b924de46da1a1ca11062a0f9c1a193e11a6a10d463c89bc86870c541f3866f07620e243008971086a22048ca89e504ba3ffc32283430b1a0dea1c4c31507ce19bc36289990b86138431d898a8687147424b8447166620fa195c13505922a1c0b182c906560ecc09a8a11147e08fc598837f175e19bc18a895b0d8a0f0c24085ad06862e2c1c48d35173e144c2c987df0fca1fac3bd85f122ce17545f0438996620ccc11f8b97071a144431a8baa868740e40a6834286ff46e415287ed12521dcc32e886322cd0d0e508866f071a1b144ad89e5043e43045e9432b8592058c192ca1107820d041ef8c7523f60c548278c7b04ca0bbe62f90488593058c1db857282c704d40b18bb084c3064c32d4163876e04d4566813517620ee411f8f910cba0eb409a8a5902c6313c130892882c704d40b183ad07aa3e449df868512a2215a0b1c135159a04d45d883ad02c604d411f824514b22fac31f8eaf189e09861528b5e82c70ee409a93bf0c6e08fc12283d51f7a0d0c28e837f15ea140c7704135826a00b400e80d704c20ce40b184af0d7e09941c08177048f33941b0416384c20eec1308371026a023400e802f085e021c06580d90a1612fc1da8fd501ae0cac19c802d048e1af470e88a90c7204c4308886b0d66143c0b14261826a035c06a80cb010e00ac00e802d011246ec1b882c905de12bc7ea826511524c5c1df8157042609c4427883d04c22142177c2c9026a46ec48183710b823302164c1352376035c065801d005a1af47ea82c9095e0994454868f1f210b261db8135003a032c35e86391faa46ec8d28c8f11510a8633e855a828b08f44bd4135826a0eec0a24255895e08740bb86be843b0ce46468bfc828b006412a8145043a464c09a826114f61afc2bc84af17922a02130c3b108321afc2bc9193047e0984594833312220efc44242618d7a18a44bd4255828a08748c9837116fe2d8c53c8a11095e04d41d886bd0c5208fc5c28b270bae1e9435a833316e61f545c089710926197436285bd15e108768c98371028a32e45c48b9516de04e45424145876e04d209cc23f12f504d649383af0032464c35e862906e20ef41a68ca5028a04d42578cba826b1afc2bc80190c520d8c31c8a3904c210644bd85f716521fb43fa888507122e4447788f30f921dc42eb8539246a04e409a86a90a2a1b4415082550439098600c86bf0af20b2451c4145924e1afc1d78339144200648c986bd06e20ef465282331c3a0bbc0a2861902ee060c1c08fc1139212bc13086150c2e0c9422786c525223164256874f1479272635f8579003208f451c4927994a32cc1b88cc1095e464c50880190d7a18a435f8579048a28e4164841912f6102453d8b910fda1fd490588010f9204ec91a88850a1e27241d993991652249c2148b751d4e13e48ff82a51da212045c9868d12b5249e59481a10e4a27545c9892714310b2650886bd0c522e145bf85d71f0a1e9421d86b509261fb45b9865d0ff21b14363860907be0f9c13a8b2718c20b243928b86947328cc51c8bc91469330635e91930c52006465dcb8912f62e5265cc63116dd285611f823d142932d651c843b146932ce2e08ca587721afc1da824523261af43148ca5075a32cc7c883d5116e15cc1a1865d07e616f431c8cf10cfa1854081875725a60e0c0d5940b02ee34dc240886f140d32ce35f83b5075a09148c986bd12763e441ea88b70ae60d0c1f985bd0c7233c430a810302121d5c1c181ab02ee09c2652c5730d7e1af431c817b07da0e0c647c6151f21266e4cd838298cf37141468c6496cf0a041438c66915332945b388a9191d3296140826f050e3292658c195157525f60ca90a886ff4dcc4be8c6f03f636a41bf49d98ede2762657c241092532b63f79274995718ac45f44938c56124a5e4c41919551e9620b87a51aa528ee1208bc8917f14442be88be90af30a45668c3b10ae4ad45058a3b16bd32ae21d86b5127f402480e87c70b5a1ffc49f86c499533fb465a84c2982744ec55449379d9e3b4422e8b609047208c20d893695eb2bd45fc49258a3a25c449249d98b8622da2b9c3d513662edc508895106850f4e0b78f9107aa15ca1a1c3d50ede22dc7f185c318263e443b788b719522edc40a85c318b20d0c67889d907a5)) (q (ReplayFast.packedGroup 6 0x44477882ed0216329c03181051ad601fc0878e7901d2136c0f087a70e62016c1a7cdcd04a306f4103405b821e39e40f081051ad601fc0858ca709b6044477882ed04963c2c00d8f0300c6367437482911e1e1d74430867d0196016c0bb8dfd115a152c2af82510446045401b840506ba0d3a456cfc727563fb42038ff106bb3c1c1ae8cfd057e41523aecd1b194d092e00d8f0302223bc4176810b194e018c0828d6b007601fc0878e7901d211b49fb86e504963c3426d81e10f4d092e0748111021604146b5810f1cf2006c7818ca7007611b49fb867d0dce1bc477882251c8206e4562809709ee3bac15f8acb1b99089637386f10dca006c78181111de20bb40858ca700c604146b5803b00fe043c73c80e9044a24ac3d38f0103ba37f4092824b09523c1c2cf8895036606d4562827187523baa125c09b01320b0c0da91311dd50896088810b020a35ac0878e790cfa1b9c37880cb09b213547828f07080a25aca23859f0946375c62c8ec31b9a159c68e860f259a230a00dc1111de20bb40858ca700c604146b5803b00fe043c73c80e904e23c1426c824b1e1611849fb86e50f2a24ac3d38f0103c2076c0ee8f0d1c8237f433e810b021e064409280cb0036152c2b4843f07ea230a00dc12501960ddc3ae8403044a088c00d859d0b65092e1388f0509b2044477882ed0216329c03181051ad601fc0878e7901d222b412586fd0de219f449ac05f0076249c4e682bf0136362c2518dcd0a7e10a2125c10f1cf2044408580cf03c2077c0ed81dd1e1a3c047208dfd25223d8c2ce917b07be31bc1de83bf049619f2456c10f1cf222b40f081dd1e1a24a62b18dfc915b09c478284d902223bc4176865d0216329c03181051ad601fc07486fd0de2042c65381051ad6043c73c81111de2032c686867d00be249c01988ad0b1218ea493c42d1022128c6eb8dcc84e3044477882ed021604146b5807f021e39e406583fd19a2152c49391730aca157c7868dfd09b6094433e8115044609c2493ccd10a960ff40888ef105da042c0828d6b00fe043c73c89270e4637f449484d51e0e12d47e488510b1e390449a89431b9924a62a583fd0196094433e81150c0209c2493c10f1cf23c2c2e38f0c924b329c7848bc308d23f447814921848217c4488cd99214d240e52285b7131123fe2be895c91fb02144f748ef8b52231611888c48f6746f456645738a2649c2166cbab076e295c1dc8a05075a2d6c0a48ac7188a0b346258ddf14750b3662682cd074a302a166c8fd188a0d3452b83b9140a025462692bd0f6613c42b987650eb2486c166830f232a312c1d682a516b51ece1a692bd11de1eca2b9c57314ad1ece52b83b9140a025462684b327f61ecc31487eb10da2fb247ec149158d23ee33b866f06b123be20b8bf28d4b1f2435245738ae626ec58f4573989a0edc4bf857291bb12d4281485b97760062238c85b08e122063748d1a90d7106400c4863936204ec5844857870e2ad2428c59f26d5213e01d80eb09da4a6404c46af89c21ec2097c6ad0d5e04ba41ec0831e2520e60698359093120ae40b8a25047e287240bca2514a91e8e09d90aa88bb11743a7477181662bec1c38a988e9f2cec03b46df81664b021a4c34907551b5e89091250d311b2e034808509a2422a2e0c5c114fe08ec51b467d915239fa15cc3b30571196e043808d098119162b3882a8c6f0524535463591fa111a30fc62d0bae1822300c567044517de06880cf07d1164e30991068aef03bc75c455ba29e0ebc76c83b50dad135e38887950aaa135c9628c6a8a7307cc0fa86c88a331b1c30f86c48a2b039487444ad8d2220e224bcd2d23f9124e7bd8bca88fb316496e444f803e2f32208c0d1019e0fa4946438381a246121bdc26926e21b1a1a2c9490502117462d428d9b06317422b8d8084571b2c75f4161868a406209ac4ef2215044e78284d71e1902ce08980b3026a23ea089c3b50166036406b80d5019600bc00e8135237625dc35e919306e210bc4908fd5088e044c25789728227236c31c88a90d262d92059c0b302c2464c0a440b382c202cc14684af029102ce0b083bd02c205240b0822b067204d41b8828d0d7a1afc1dd8a211422006457c8383029e09540c18177030218645fe85770702463497e887d006a0dec059922b0226270c51b8b7717062e8c04a841516d90dee19589d524820dea1c1c28d02c208ac1dd8af90032284419c8a210d7e0ebc09a837106c208744e6917702fa05ec6379233082248a41c144118656275484a8bc68707270c40d8b68851b1044115c3b502c305841df822a850f2fc462d8451050335647178d591a8a36ca115c161026a113c1c18ba7095e0dc48c986bf16d21af45c7857904560ec457c8971051a0a0421a868f18a10a065c186291742270c53f8b2d087604ec1998f230d561f1c14082870f463a042e9847c851b05841d88a11026a2e9c1b88b8323262e3c28886bd0c522da435f84af02f6266c0f9848301ce043c8ca86990cba2e8453f8b2d17461ad421d828c845704d41c18ba7089e464c5c78371095e05845cc8a1107620c0c0b5928d078616bc4e18a7f04562cb2227c161026a0edc5d24411826a2e921c1c3b702c10b3e92a8415059d0d0e79f93790896101c2d1428d8666176c40b427593aa13020b0c161026a31242b98ba684e3) (q (ReplayFast.packedGroup 6 0x1ae02d803b1e06006c0a688611f9e3c2202dc03b1e063c2c28d8ca708da006201dc05b008a00ec6ec8f0a80b701ac782805b02a212d478383fb097635ac25180450306329c04d805d177a06e4786840306b6055c0da81cb109e39020dcc045177a016c0a8829d0036060c04d805d1fb612b4201835b02ae0efc0bfc2450cf905460c1806b01bf2f0c00c405b808a10a201dc06b1e0a006c2a580df0306329c01d818102ee39e46fe86fb1e12140c9f085048077037c2a5806b1e0a0114653805b1e12162401d81811cf100ee65384bb1ad612d4783854f08c63c3c26883fb007611142fc863a8077329c075803b094601743cb86f1101e026415f81b503722ed4720855b0cf9016e06f854b00d63c140a88e790df6016a0a8c18101bf152c04d806b1e0a011400d8f0b01be329c230815102fe3c2426585cf1cf207143cf86ed1a3617146b58f0d039e508c0fa83b5042507160358f05008a10fc1fa8bbc82ff12ec25a8d6b01ba3c1a0a8c06b1e0a011400d933907fe3c1c06e8d6b088239e42e38f0d0b9e4b7478440df80ba006c7ea409b808a113a035c05d21ce011606f8f0501360ff429e80451e12146c65380f700d63c2c16b8dfd0886173c2e28e791e1a13ac97d84470a9605fc720811b1fea1bac68d939f1ad63a54043860102a105fe02e8089038a047c3698d6e8137146c65380451e1201ac78580df1e0a0b5c6fe8f031d9a4f9437287110b9e026c73c854b02fd146e00d8cfa8887006c23284731e06329c02e8fd485af01ac78580451e12037c78282d707e3171478642d78e463b347fe417f8236110c72040df80d63c2c0228f0908b2006204dc5cf0b8a39e478684eb1fc501ae03584a30b0e037a035c0451e1214fc781814d0a5e161c0c18ca700824f94373878d00d6107c78283f9013505362348183194d037e29f8f03008a3c24297814d1e0a060c7f68ca71e0e11a402093e5094a0fe406f414d8a7e3c0c0228f090a5e006c22883f7029a060c2138ca71ad601049f284ab01bf3cec37340458036011406f8f0322ba05fc0c1818f90c200620bfcf0507e23c2a0bac01b2641054e3eb858281bf011400d915d1e0a14fc785805d24ca0e0c96e88a71e1a3c1c2a690bf1ad603747ea8ca6808b006c0a980451e0a137c06f805d0a7a334428581bf22ae3f540b9c27d028f1a4c33e40df8a821ac428d9464808b054c06f8f0b008a3c0c2a0851b102501160a98f0b008a05d454b8ca681bb11842a74045896a3c1c26884bb01ba35ac0b9806902a63c2c2518dfd0aa239e46fe81dd01da006c0a3814d031e44cc3bf8e951de2011470f82c70de61bbc7f9907912560b9c08d8f0112a23baa0b9c1531e160b5c25d84b51ad63c1c0bf8173194e37f423085510a9f437c68d42d79e163c0c2a08ecd0a363f9422181731e1a39046fe854f1e2a34620a9c4a30a7e3c0c0c18ca70a5e006c0a981810b0e39e416b846f10c23c3c26f8fc70a161a4c5fa867c90273f1c78283f188a6006216bc0f3008201dc37286e70e221e34035841f1e0a0fd400a84df088e152c2b288131bf9066e65380f707da0fc4780819b1dd60b5c33e48dd860213a478e475d9c0e19f22bbc0f1216a02622afc17b1bf9011e2558046872f157c1cb401b8036006204dcfed1e0d006e00d8f0901363c2c2398ca7020e119e2e78e7884973c3c29386c48137006c784824b01363c3c23a8467194e3c0c08384cfa2e6094673c80ff8b963c3204dc24b00363c24069809b0b26184c2b0892504a23c3204dcf110d8a006c78484cf049603a48b993c71e063c1c2348085094a329c0c2810901fe05f473c8ef11ad637f404d82ed00ca0774847424b80363c240748bc31e0a042407f810700d2132c2288ef11ad639e4781807f04961bc42bb8f1105da23722bbc1091de201a400d8f090996041c73c80ff1ad601fc12586ef12563c042bb875c91bb1bf4456c1dd0d1705f46fe457780363c24128c1070b9639e2125c0530136129c78383ff124d026e6eb81831b99006e0748111020a043c0858ef11ad639e4653807f0076018c00d8f1101360a0c03b8e9504961eb46868bb90d1a09447828861126a31c43788eeb11ba0b9c78384d10df9094600d8f1102223bc40858ca7020a35ac04d8d0d0d1a00ec07480770f5a2ee42c986130b1218f204dc01b1e22042c653810f1cf204146b581111de203a406980d10dca1b9c37487890de2006412587ad1e1609446e688ad1e1a026c2bb8f0308de3c3c346861318fe3b0c34583f51e0e190425484d3091115de29f83fd1779026e6538063007601fc43081130a7e017449585771e023bac04d8e951c3e444c25181b50372401c4a8d1311c81026e21484a31c020afc04d48ad994e00ec4568f0510c2118c02e8f0f0d1a140c2518e1f01363a544a4c2bf12870b0c7008eea915b1eb478591730ac23c0c2c9846f1e1d1eb6236847708c23c0c78785271e091d763618f0c84a31bac39b8250849707840ef8f0d044b1b0c780405b82ee37f200dc10b194e04146b5803b01d2006c125886100ee092c78284d900b63c340888ef105da042c6538063020a35ac03f810f1cf203a437282250f4e076c720424b84963c2c02d8f0d00363c0c0888ef105da04146b580d3019e15847ad844725223fb42fc83f50b1e3c1c26a84a9090e0d7677f87ac80b7) (ReplayFast.packedGroup 6 0x13ee15f808f003619f495f8aec8957213406043c587fe406c7e9433582f239e2125c459008a3c120ecc0df018200ec6e680431e123c2c78384a703b2213465341d988e6053206fc0c11e1200ec6e6804303b2329c06f8f07094e05345e1847522e6092a06fc1d9018200447f680de83b315e4060840f1e1200ec6e681851cf205f46fe81d91e0a132c19a8f070022023478480f10b963c34273821f1c820f1427c8018878b019401d8dcd0086006c04c8d8f15260b943d88f00866b132c03280f1008601fc25383fb0132090c37986ef0e1641e436a8789027a4d2419a84890aa6155c2ef91c683b303040c28e791e1245cc07f40c19e123c0c67f8ca70032119478581850ba639e2023cf0901e200ec6e6804309563c2c0ec8f0308ca14c487980470de6005406041d989563c2c784803b1b9a010c00d81d91e0e129c264857708e60f120ecc4ab1e163c241f881d9095600ec27d88a7031513ee0ec804507fa006c1e2845d811a00ec6e680431a3605342518fd310a2163c0e58e4083b312ac7858f0901e200ec6e68043011e3c1422c84cb0aee128c2538f07011a0ffc2e78e7909f621446038da31c82150c2c781d9194e072c22e41d987fe076227dcf0907e23c2a267c1791bf912ae78480f10076373402184fb099e152c4928f0509563c0c0c280111cf205f47838dfd094e4d246ca80988957132c255492581e200ec6e680430ac215947868dfd0856045c38986f120c243cc04c813f1e06128c297805322b5133e27d8f0901e200ec6e68043124a3c147f68f07094e0264377878912560614267492b9fda3c1c7848f031916163c4958f0d0b9624d60c28e7892573d6c27583190b852496784803b1b9a010c26589251e0612ae25584510aed249627d884d80361d4227dcf09007637340218ca719fe3c0c27d8d1b029a1b9425184a70e3a3c1c04680111fda3c144268f0d043e368c720858f116a072c73c484d8b96135c2af8e7889f73c246538cff1e0603c45e18475008a45cc7878f071e1a42ec379907908564aec319843f87fa349c2c6442b807637342a58565280237f2008c3ff0a9600ec6e68011008a4f1c2b28f0d1bfa07ac98487131fea1bc43758d1b194e014c0c28e790b0e21346eb401180223c240eec4b502e900460ee8ca70b0e00420eec0f109f63c14265803b1b9a010c1ff854b00ee1b9437687950f7e10fc00a81dd1bfa158c78685cb1cf2152c1ff8f0509f603c401d8dcd008601dc37687bf09961b943ca843f002a157c0eece471fea132c08d8c6b1c823c3442884a309f900467468d6b01e213ec1ff8f050996152c029842b0946077478580110aeb05e423340118a963c14046803b003637f42ba8dd10316139c12f82e5002225340f48e411e022a0c30e80270ca9077601d8dcd030a05f473c8dfd1bae077402d86ee89f70ffc278854b1e0a00ec6e6845917863c2c0298c87030a161c2158d6b1cf205f42518dd71bfa1bcc83c9348808b006c02289250789011600d8f0d09f61d4402244fb87fe13947f6801b125613ec2828f0889f7152c00d84f1099a24d46fe84fb0b9613e44938e791ad6071c6e44935807615940e28e2d03b124ae7f6854b09ca006c25184b509723c246b580f1099a249c6fe87510389249e03f803b1b9a006c08b81eb20ba4c24172871311b21bc46eb8e78808b329c4928fed0a9600ec6e6803d1c82249c25184b509723c240e28d6b01e237f40dd80450131249e7e98d890851249600d93c71e1611cc78484b525b9229e2b68fec839700ec6e681bb02321b94373871d0de2072c0cc41e58076373472081bb194e3c0c67f8f0909ba3ffa0e5c03b1b9a06ec00d81e703ca3c3478084e70c3a120c0e5484fa3c20ecc0d94813807637340de80ed1bfa077440984a3226e375a409cdfd0b9a1f8e00d915d25ba4d622e6c03b1b9a006c9a487130de2375c25192dd0b9a3c32103c03b1b9a12dc3b08d6b0de61bd4378807f01da41e439b82071c821f8c0be94211bfa152c9a4420781da00ec6e681bd03b6081a3f1c03b1b9a1f8c0fd859f2522152c2b1880fa69237f23f1cf0500d200ec6e6801b1e1a044c0f084430dfa4c241728dfd03ee229a37dc03b1b9a06dc08c8f0b0df6421c65387d71e051d8601d8dcd094612dc6eb8d6a8bf7006c45384dd0076373439091190fc63bc42fd82ff0ec11f8e0ed86008faf0ffc029902a8df700ec6e685cf1e121a2c07985c709ee3c3478187231f923c142c784611a451b4e2c78fc88d17080c01d87e28c0303e4103455b9a32496c843451b8b22367a221c54d0aaa1a2c7854441830a329a020c04127ed0f163a88ca685af4f1c78641cfa0a6329a0e5ceeb158a3bc20e2cf09194e11cc5e185651e1506e60f187110e3a1e9c83a909f05ca0f141b1838b07d23c020a8cf1105da3bc20a6cd1b01d63202090cb910c5a2e3a06dcca71a36435c13e90951ad501ae27780e680b71e54388843f002a057a022cd95023500ee02d8183194e011401d8f03003211bc0a6886100d63c3c78486330b124eaa04dc01b094612a49328383114e3c1a022c0190136016c02281811cf205dc6fe8183194e03cc2c6854b00763c0c00d846f029a21847878f0909be1584346869322ba0e5c7868f111de2048426d82ed129a39040e58151029e036a0a8ce450cf9026e02d818317f2)))) (q (q (ReplayFast.packedGroup 6 0x5e01d80451ad602a402680af002e3c0c25c83c4802f02b40da80af080a139405480171c8201ec78681e70076373408c80451ad63c2c84387070e221c748a981991bfa163c24c84b70aea3c22056c0451ad602a4026807b1e1a3c2c00d80ad096e0712057c0451ad602a4026807b1e1a3c2c01d8dcd00363c142a680af015a128c25b84b91e123c0c49893ed111502be03d8f0d1e163c14054803b1b9a005c7208119036a156c78187d71e12092c00c40a980f63c340228d6b1e1612046538165039603cc7848e7907ea3c1423081d30a9a00ec6e68d151e0614c40a98d1880f700ec6e680451ad63c2c05784a3096e12e47848f0300f6329c9f286e70f1a222c78288a7031901ee05780451ad612e478184b71e12128c785803b1b9a01ec782888b0f161e5481085cf066a37f203dc0af008a35ac05880a7015200ec6e68f0b09723c0c29884b71e1211942a480171c82101405b89cf1e063c2c78484650946020401d8dcd036e39e40bc8dfd00ca078c096807b18fe3bc40ac8f10825b00ec6e68e951e163c0c29885491e1e1b042f68c1e816f01146b582e1016300ec6e680451ad602bc25c8f03096e3c2425180171c82046400d80b1015606d409681d31cf102c601d8dcd1e1614c40258465009a015c6538e9527ca1b9c3c69061084608fc7b940af89ce00ec6e680171c8204640228d6b1e16006c1358f03054e02c4057931b036a008c653908709ee126438380b70b1e45b2153c03b1b9a09ac781804b09ce005c7208119010201146b58f0b00360afc1598023009a015c24c9257194e3a542c7864100c611b46918e7904be0b941578eeb04320a9c3a686e90daa4f941fb8f0907ea3c12159c0451ad6006c8a8412d8076373478580171c820464843870b0b9e3c2409681ff0d1509ae0228d6b003646241df8dc8802f01146b5801b04d63c342cf81fb002e06d418881af0557007c0d8c3b10155005e0d88f091e1601146b5826b1e1a139c2cf8de51e06119401d8dcd0a62012c0fd801b011a039c1ff8dfd022e421c383870f0e921e543c990211e0a3f4ca2384a3083e005c1558393038e119a155c64105ca0e2c15982ab1dd50ffe0228d6b04d63c340e6889484d706c478485c51e15072e65380f702c906c600d80451ad606c47868f0b04d607bc0e5426b803601146b584b704d602b474b801f076206aa135c01b008a35ac0d88f0d1e16071c0e5c5c71cf106c625b808d0b3e07ec428826b0066008c2f39051015e165443840459e1600ec6e680451cf206f41ff80471e1a13740d88e410b3e3f247818531039637f408b82430946384c10f41cb8b3e213a0d8c0451cf20ffc786803b1b9a06f40238f0b0d1607fc096870b0df504b639a85fa808b3c2c046803b1b9a04b465380eb008a3c142308d1b036239040dd84f70396011c3698f02836304b46538f0b008a3c142308d1b0dd61f6424084ab1e1a00ec6e6859f03623f247f28f030a960bee29885828363120409684ab1e1a167c02281f509ce011c0da8fbf112a3fe2022c481025a12ac7868ca71e1600ec0228e410b3e3ff40c64045880a03ac01d8dcd037613dc22e80451e0504b6785803b1b9a006c2258405109a3c0c29881b11f8e3f2c17d81790a9637f40968e41197e455408d412da002178404681ef0f9604b434082b3263d06c6225803b1b9a011c0da81bb1c8207bc0bc8fed025a0c440d881ac825b3b0c7f6808d0062007c096812b0ae21494a23444b8076133478187d7089513367828f0b02f237f42298f05007637342988551099a38d406293090e361f6c2c144cd8a62054a25ad1531fee3462225cf0b007637347848047036a06ec720817907e2167c2738c5f1ff10ffe2e38f0a85f700ec6e68f0b00360bec25a8f030a6213947618fed07fe06c4225850a8957329c075816488973c3401d8dcd1e163c0c2988e2d0d762f3c23685c7066a329a1ffc58f007637342b6859f1bfa39040f18c9087eb006c25b82fb89ca1412163c0f301da329c0f6d12d1ad50766075844082cb3c2c7838165038b171478441659e16329c00d84dd0a0a137401d8dcd007a006c25184b7096a35ac781846d00ee053437281b5037a06ec3be87111cf239048a988d9229637f417283ed18de3c041c581ed0791045686f80768183023c5768e95058e3bc417d82bf008e030490e83b51275037e0be881281830ecc55f88af096a456200ac047039e011c01d8dcd0086053468d881d09461b94373879520c20304778805f0076373406f8f1121fe3c140b283f5002a3da474140df89c61a4428440c1857e017c4a14047808e3bc42558ca7018213ec02f803b1b9a037c08c8e41022e37f408a894910390456653805f01123c245e18473038a0ff47038f0b08963d8c29d88b2808f12ac01d8dcd01be045c6fe80c1008e076415f8115178607141fe9247088d045625581d9057e329c06084fb00be00ec6e680df0232390404481171bfa002c08a80471e1203c4021801b029a346c25184a70dd23c1c1ff873d10a208847868eeb099a172c73c88dd12b23c4478081ed107913ee25580470cfa13ec0eccca70076373406f81171bfa046472080c1008e20745e181c507fa111c9238515077e3c9a06fc0c1008e3c2401d8dcd0086037c78581d907fe092c2558ca7029a346c40e84a30dce418409f852f1d06) (ReplayFast.packedGroup 6 0x1cdc7788849008207ec6b585cf1c820b4c78481b709ee43b4781400b80263c440038f0101363c34101803b003603ec00580c105ea03c4424400b81363c2c786820300223c1c01d8dcd00ca002c0348dfd1e0a053478480df1e0614c42528112829b01a478280651bfa15b4785803b1b9a1c8c7e38f030a8a14c448740fb9e1a026c101803b01f603b407c8f091ad63bc404380c301e307fc0c540c1800e3c040ef80111e0e021400d87a70e6201043808d6a8083077c01d834e8027001c78081df00223c1c042803b1b9a0be40098f03008235ac02180ed01e203040e7812d80c604b2060c03b1b9a01046b581bd01da004c78180071e020be40ef809b1e163c340088f07010a0304653806308c2422c78283470e4637f2060c0411ad603c401d8dcd037a03b40098f03000e3c0417c865d03be026c786820300223c1c042818b0e463c1403486fd0de244840608d8a825b417c9fb404180263c0c04d8f0b1e1a006c2e78f0909c2094a009c0071e020be40ef809b1e1600447838085007637342988013194e0104005809703d9044e0088f0707f200ec6e6804b083e1e2c3c887890e1a121c09f858f036a06dc8f08e40812f12a4121404180223c1c042809b1e16001c78081df05f2004c653803b1b9a44b46b580ed095200569f786fc8027018c23680f320be0102003c09b040600ec0c8803b1b9a026c78580131e0614c478680111e0e006c0038f11197a0ac46b580890952090c08c8e40800f00ec6e680131e06012c78682010036044c270850d1dd6080c0088f0705e6001c12b8089010e39040eb8d3d1ad620b42548d8e800f00447838eeb0c863c0c00d8ef122423a547cb87530f5e45ac00340138226073c78682010036044c270850d1dd6026c78580111e0e021401d8dcd01e6004c23087ad1e0a3c44668872305e6152c9778dfc802703cc01d8dcd007a3c34100801b022613842868eeb27ee1b9c37880131ad606f404b8ac5057e2bb4778801505fe432478740138dce418437287490dd203cc01d8dcd007a018c100801b09c2143477583c300223c1c04390ed1a2a0ac43578257057e06d4788884705ca3bc43c0883d05523e5c00981db2131044e04d8f0b0b9e3c2207fcf0b0076119422c8f031e0a037e391818a81373c3404d801901be03c40f68bc281bf006478680111e0e026c78284d100d2021401d8dcd00361384282850b0946037c781886108aa22b478786930d1a3bc478880f905da1bf43788dd703d9037e78684e10036141428584a300320044783809b1e0a0fec268803b1b9a12ec6b58dd70dde1e2424480df0022329c2318f0f0d261a3433e8c71108d03c601d8dcd037a011a05bd12d194d02a60be88131ad5026e2b084eb088e008c00d803b002e3c248b98f031faa023e653807b88d2006200bc56109d6142c2238f5b19ea12bc2c64011802e004404d82d68023023c6b5807b1cf200ec6e681bd008e0044781804b002e05d42518207194e21840a6409b80f639e40478d6b007637340de804709ba005c00d8fed08561c4c37887610a09023e04784b71e1202a404d8f05278e005a058c065015f018c6fe817d194d026e03d8e79011e12dc78484a300223c0c0588e410102076c05b80f1015e026c046801b05ca039c1008f0105f20bd41758f111de2193c1698b37056d03c603d8e79016239040ed8081015e026c04784b71e12128c0088f03011a006c4b683b3016e0b9407382011e020be417a8f11018b193c7e140b788a2132c03480fb0f7102c60e6801b015e167c18882ab072502be04784b71e1202a603d82508137023c25b8f0900f639e427380fe811f05d4784807b1cf2004478180170076373404d808f0a9615842b18f051bfa132c2288f4f1fee4d22047c0a9011e329c98d83bf1321023e0ba8f090996004478183f700d2023c04d85ad00f639e407d803b1b9a012c24093e519f21b943ca871d12621ad410f8e41010204640ed81b7103e066488c86cf1f72145c19985dd203d026e03d8e7902ea03fc784408f80223c0c22880a880f701ec6b5808f09ba12dc7ff408f9e12023c05480170abe132c00b808f015a0044781809b194e4f9437287110dd203dc031801b18d63c3410f825f1c820b9404081e3211502b601d8dcd022e157a04dc185002d023e0088f03002e023c37293e50881023e2a580111e06005c3ca871112623c142b0842b1e1901ee00b818500f6152c047807f00223c0c00b803b1b9a006c65380eb013606ec72080ad09ca10142b0856511b23c346fe82e50856045c0f58ff520ba1bac26d90d31e2231fc78740ad994e152c0088f03002e00ec6e68f0510c21d3c37287950e223d3c0628113261224a204dcca701d600ec6e680111e06012c02380ad10c2026c0a640ad808e01ec01d8dcd00223c0c025801719c615842518f0d01323654215407b8022005c0c2807b1fda218203dc03b002e00446e6807b1c8206ec0c28ca71e06012c0a684a303c901ee03f8017007637340bd8dfd022e0c6c78681eb00f61f2c1728fed1e0a044c2aa81d920b901ee00b817b1bfa0c6c786803b1b9a045c0088f031e1201ec054cfed1e0901ee22884cb008b31ac2aa871b0f3e3d3a008c017007637345588d6b00223fb478281dd1e12011c07881bd037639e47208185194e2f0c3a786e502f637f426b831b1e19)) (q (ReplayFast.packedGroup 6 0x3dc37687bf26dd002e00d92dc800300ec6e68dfd022e00447838f0509a2006c25180011e12002c78184a91ad6004c430804525ba3c3200ac79b0f3e3fd437688e92611004e01d8dcd022e004478384d1000e39e40268991106206140da8e411e16078c2298551210e016c383400b9bfa000478484a31e0a006c0058d6b0026329c96e8f0d03d60054077877f1de100560038e790026329c0c28f0b0aa200ec6e6811700223c1c2688069010a006c984905d0e3641e43cf88bb08be3c3c3bf80411de2141c6ce84e31e21004e075803b1b9a045c0088f0709a2021400d850325ba1f8c786854f03d6118c82e80411e1d002e6fe80011e12001c73c81d31a290006251803b1b9a045c0088f071e0a0fec03480071cf2021400d84a7094a35ac7818059193e462441881b51c82078c00580f701fa329c778818505a60b747858eeb1d2a1544000821922c1002e0f1803b1b9a045c78280071cf20044783800b0e2641e483986cb03320b942c88f0d03ea0f342778f1105da0bcc77882d31dd5002e0f184f10076373408b80111e0e3c142688069000e39e4042930918d615447868f0b03ea06146538bc3007a01dc0cd81b90dc9001e003800b0b963c22005c09b0172002c781800700223c1c01d8dcd002600546b580ed0952375c37986ef0b5e41e40ad9349015d005604d80b90016001c0f080111e0e00ec6e680331e0a0b1c36580a920f20052019c097013602e40088f07000e134c0f08085003600cc2b2842b1bfa3fd403280b1019102a605c803b1b9a002c781804b000e07840088f07058e1b2c84486e901e1004e04b8013013602e40088f0700163c0c1fc803b1b9a012c00384d303c2037c6b580f31e0a0b1c36580a921121ba43d48487082a03c603b88bb01e2329a079c0111e0e134c00d803308561c4c3d4821b090d037e1fc84a91bae4a6424340339f8e101c0118033039a06c433240a981720044783800709a607840428069058e1bf204bc01301360044783800b1e060fe4003803b1b9a39042c888b50e421c9c83c87af09da128c20a8d23194e05f46fe87e30235004e01d8dcd00163c0c025800700223c1c0098e41023206dc2c880df027d004e04d80b900223c1c0058f0307f200ec6e6804b000e134c0f080850036004c281850b0946137c7828069058e422c83c878f083e0056430817d0886203a009c00b1e060044783803b1b9a004c07181f71bfa045c04b8d6b016200ec6e6811701720044783800709a607842d6808520ba152c2aa8f05119e1132009c09b017200ec6e6800b1e06012c0088f07000e134c0f08085002603ec00a8d6b016202a4653806321161ba483c807721a6218478784df0856113405bc6330b1902c607980b6802b026c05c800b1e060044783800709a60784042803b1b9a03b425480b1002903ee01d8f2b0a8d004e04480a9036a026c05c803b1b9a002c781804b00223c1c00384d303c2021400d8ca700c603cc009908b08de218438590791e1e10ac8ae81430d263f1c79b834d20aa19f2054c09b225a02a204dc09b1e15037e49988b48173006c05c854b01be329c07893a91e0903c6221800681bf01cc05c854b00163c0c008801908de218478784df089a184c7888d570c420be41798f0115363baa05cc0b9007637340058f030096004478380df1bfa03c465380fb01fe3c14430811481ff0b9400d84df0aca3f1c2268019005e11bc6d28f0f1e02184c17c8f1081f7080c01d819081e3037c6fe80f11de20b940058f030076373407d81191c8202240fb88191e0a006422980fe81f7037c6fe80f11de203ec77582f311723c4207dc0df1bfa03c477882e500163c0c003803b1b9a022c45c8f1105f23c040fe88191e0a03ec2ad80ff82fa3c2a07dc03b1b9a06d40de94051ad503c600d82eb05ce0bb47808eeb1e22022c70140df807637349a480df194e17340f640df9fea1bac05c803b1b9a002c781804b003601cc03b90d310c23c3c26f850b00831a4c34681508017080c01d800b20a6061a005d0530016390404d8f0b0082163c42740c18112006c17280e709c63c4417c82f304e23c0204dc5c7000d010600c9053194e0104787800b1c8203cc03180111e0e001c26981e1010a37a478280c10876026c37e87030f521fa44af84a30a061a343348f10818300648298ca700823c3c0058e41013600447839053194e03cc031800709a6078404285b4813704940fb808900360b9407384e31e220bb417c82f31de23c047758733077244c2020c47708c63c2c6f48f048017329c079803b1b9a002c0088f07000e07842c888b50e3a383a009c0111e0e001c269803b1b9a006c031803d01e601dc37287950f12056c17280e709c6137c7888f0507f622ec9c785af0cc2122a005c03b1b9a06d40de8d151ad5001e1018f0d01360044783800709a23c142648f0909aa3c440058f0b0076373406f8f030a62004c2b68fc70b261b042a28bce802700ec101818a80173c2c01d80df1e0611ac78785930ada062a003c09b1e1a080c003800b01fe3c22005c0131e22026c78580070f5a329c00590531e05002e0098f1101363c2c00387ad194e3c34229846b1e0a3c3c89685931ad6152c2b685cd1bf9001e0098f11000e3c040ef809b1e163c340088f07010a00ec6e6801b0016329c01e80f327ee04b437582eb05ea) (q (ReplayFast.packedGroup 6 0x2c00b8001007615b40c64017802a3c2400080130a4e3c441fe800b194e001c73c80111e0e4aec223801909d611cc7868f0b087e02b4319858b02f637f40f5908d0eba0be428a83ef1e010056000801b22ba006c0008cd109be00ec25180151bfa37a47168e070a16002c0b94015803600048af8d6b09be004478380130a4e3c4426a800b194e00540198f0c802b002c65380eb0076373401e81eb124e4c24720871303764fa2009c00b194e00040038e7900223c1c01d8dcd00363c3c0098f0909be334400a8dfd22be35ac075804308ee3c2c00b8ce31e1a128c26981eb0856249c3898e4120e6146a021c03b1b9a045c78790d90016329c68d86e50e22057c9f381eb1e023c3412b90d6802b000478790d90016001c73c81f10e46005436680c321ad005600084df1e1e436400580071cf2120c86b40139e1e002c65384750031002e426803b1b9a3c0c0088f0700163c2425280131e1614c42328015176644b425f4015802600ec2a44013800e24d2005c0071cf2061482980071cf2133c7858f030036420c74a81ed0076373408b80650a62004478383f900960214254800b0842004c36c870d047e0502009c0111e0e0fe4254803b1b9a14c4025800b046e1082005c03b1b9a045c032853100223c1c1fc804b010a1e2c3c886cf0e1a08d40a04001800e39e40008179000e39e40008f05194e002c230817b1e15002e009800b00223c1c78280071cf2153c04d40138016000478280071cf20044783803b1b9a004c7848179194e2f0c01e80f70229004e00580071cf200040088f071e0a00ec6e68179194e05ec78580dd08c235ac45d8d150f363c0c3ec82fa8017001c73c800103e23c14008803b0036152c00580151e161534786821300263c242708fe51cf61afc2bd87fd0086059c63a92d32815010e0038e7903e200449c58f630b51004e78280151e1600040038e79001605e465384610076373401e801b03e2084c2a580111e0e03dc03b86e70de2004c0b88f63003e39044b780451ad5004e78280151e1600040038e79001605e465384610076373401e80f700ee1b9437386f10f12004c781801b03e2084c0b380431ad60164022c3b723e5010e0038e79000207c478280111e0e00ec6e6896f094e39049c9895e802b001c73c817b0001002e0038e79000205ec0058ca7036a152c782803b1e1611842a68f0d008e007c149801525a6011200ac01d000e39e400a80431ad63c2402c80131e05011e7828f0b0a9a3c340058ca70a963c147858461000e39e400081f1008a4e2c00081290076373401e81b5000e39e40088f071e0a0fec034808525a600546b58087038e010c7208f09023203dc00980771e061b9420086cf042a00da022cf0b0d7e1bfa021c3e506d100560038e7900223c1c78283fb09a2006c0238d1b09c23f94372861d0b1e1b0c3c488470915002e0038e7902f2000678280071cf237f400580010aa2061478540018016000401d8dcd1bfa045c0088f071e0a0fec2688069000e39e404280451176005438987a90de2257c244858f0c82012478685911c8201340da81c71ad6010c04c80ef013a1b4477882bf042a0a8c91d8eea809b001c73c81ef03d600ec6e6811700223c1c2688085035e061478584b508b23c0c784877f1a2a030477885ef1ad5012678280111e0e37f400080150e261ea44af858f0e321e143789073000e39e400d81f500922124775804d00b61b0c78080971c820eb41c9409785e2078c777404d836a025c0268e40812f06d40038e790076373404481c70f0e35ac778804301de0262026c0071cf207d400d88491dd600ec6e681171e5e0892024cf0500223c1c1fd84d11bfa00040228445002a1c4c3d484890c821c643c290610de2002c01d8dcd022e01a40038e79010a006c78888470cc2420c74a80490da208540268e4103c6025c02d81b5027a08e404e809b83a635aa04bc4331e020f241c583b70575016e0038e7903ea006c109404d80d2004478380850076373408b83fb00921b4410a80071cf207d426887a9091219044af858f0036013478081e900b6084c01d8dcd0092418437880071cf206d40e3813d1ad608e404e405b87920e2c10781ae809b0ea4982401580223c1c7828dfd00020fec268800b0076373408b8069000e39e4042801b27fa31ac08d93e706c63c347208f0121063a54024801509121eac36a82191dd60fb479440158036022415880110c820052022c03b1b9a045c0088f0707f6134400d87970f361ea47fa848918d6046c9f386411e1a390478080890562005642383670752209a005cdfd1e0a0044783803b1b9a329c01e800b008a005445d40458016063c01d8dcd194e00f40008dfd022e00447838f0507f6134403480071cf202145e184631e1e067c78880331e1a07ac63591610e261c6c10a87a90f3e12242228641108e198482e80f501d63bc46b582d3247500ce01d8dcd022e001c73c80111e0e021400d92dd225e12ec0208d6b01d641744a681e91c823c040e483ed2295002e0c78ca7000237f40088f071e0a13440038e790a961554786800b178610ec231912f1fca3c3c2c7819f0082257c1ae8f10801700ec6e6803d00223c1c78284d100163c2407b80770dda1efc27e400b9e0a001c73c80111e0e3f94005858f0976257c6b588810f55004e0088f0727ca) (ReplayFast.packedGroup 6 0x2f1c0c1912d21060a0400783bb098a04947a98f1b04da3b42092cbdf131a27a456b89a7125a27aa08dc1490d7e0ed408d86c9075e04a42d081fd024904a6059833922520022092c149095e0494059837b02361b2435f83b50b160ef40948751075e17da094c0b302520ebc2638186825320444148b42824b052409286be8237052435f811b024b002429f835b0c31046e0a486bf0b1616241de8123095e02cc1bd811a824710a43a88079075e316468f842e82372d0c08cc3bb1649045e0598b12822b034c06c8683000d044e870849a8203175c28f823f0c5a470a07fc13b047e0d5c17486a50ecd03f6059838715b903ee2be8bc8800b001448e40f783be1802079d1a311f503c61a6877081df18ac3d240ed802e1c92075c0b315d103a608792dc81bf02cc8a6401583fe0052002c67f000903763da875e81b71a3423e86c481871a846af40c187ce10d205dcb3f192902e63199252816f1dd43b189ba8163084434440af875a2ec2056d1b524c24c3a054c0b3070e2c8a04ec299214d026e20b8631047e3e0c28f4099847e32b204bc38704b6000202ecabb00ba2ad2047c3570f3a02cc56c405d80ba2a7203dc149159901de33c87990b7a200a034c4f9096621dc6a94065a36a226a02ed1b31135016e3188744808f02cc023889a80b30d7c091405584ee2d02029c6c906ee1aca024d37f262d011e1c38b208073218c53540378bb6191a019c0b30065005e1d883af048a0ebc02383c70766448c01b848d09220e745418663075a342c01c801700920d045ce815507b64e7428086b30c36184434a4049873a198c029805500920bf434e86970a0209ca024c62905fa19cc02484b70d310156820882111822f2a029cd9705fa4d6c18586330d2d005e01c83af0762448c02a8017105500e61d783ad0762170402383c7006e0ebc1ce8491150632dc685912300b200e2024c6df00c638dc73740398092342c02383c7006e0ebc1ce849115060eb41d991230716163c25184c500b61b0c1a4803900ba014c032896502ba34dc074806900f601dc6e1827f18c901ee718827f18f901de08c819d0e2e1bd404c8d5b04fe315a034cdcb1cea38f46b488b5222a375a032c68f0cf9016e02484c5008e0f1c01b83af073a12445418d0b0cc612341d991230d321a543bf86292812016c08686c707321acc5ed88111a6e018c1bc901317ad018e4cf8a0914024f2c4d8405ba55a039a024cd0b008e0f1c01b83af073a124454183b1096e0154024805b0d32040c6b6801f1d0a05c202dd1230d860d2404f879880ab00dc02383c7075e0e742488a83196d01261d88047078e00dc25b8d0b075e0e741d691230092040c27a815d01761b1a024c3b1008e0f1c1d990a3006e12dc68583af073a124454183ad22461a643618349013e01546924037808e448c01b805b0a0203840d380490d5e169a02dc03700b34ab44ea404d8d7a1b7a025c82b1d9100de02383b10766130441980d102061a7434c8675006e124c132822907be1b2417783aa806f0ec402383c707660ebc26088330202040c1d686990cea197425e869d0a4e18a40748059081e428c2c784a311de06a40258c5f0d860e8420186b3006e175410a804d00b60dd42c0806900c6019444d91eb10e6020c268895f0f5e081438282e704b20bc4779406580d222a411f82e9026e04cc47e8c9a80c729fc51b93d106fa2b8a02dc9c3138e265c9e5837d134101365d08a8117524f2c1be8ae48097168c11886228093069c5bd8a88808f011c24a80490cc60ec4956917d056d01261d7839c808f0ec41d983ad073e0e6c1d185a7232216a428e8529008e1304261850120821864217802100a60122023c3b107660e8c2d391910b5214ac28e839b075e0eb4851941f008e02ac419802120820126363868d060e212415b81ff24a60622023c3a30b5214741cf856a808b02cc31b4043938a2142020ca110d32324c363403d8d321b1c1ac84ff0ff900ee3168edc8027491c00940338d7e0524960401b99aa338200bc37906f500562b4938a80270c9c3fe918280230b246e38dd3050631a2005cccd0e82002c0088d0905063b9a008c291050a3282005cf5f199e0a2c75d40078b7e1b12000c00b194e00040088f07010a00ec6e6801b00263c0c00a854b002e3c34269800708de11b42348f0f1e163c242b284df1bfa142c08b81eb00821a4c82e80f51de1001e00b8f0d002a004c781803b1b9a002c6538001000e39e400d803308563fd437593e525e2346c78480f51ad6137c778850b03a61a4c06d403380263c0c00080111e0e006c01984a3094a45747844033802a00ec0098dcd1e063c2c298800b031a05a4a1580111e0e005c78684d307f2329c01e80071cf2107c3c587930f121bb424384ed1a36163c720882f1ad5005e00a800b000200ec2b685610319005600c80171e12000400a8447080e11340098f030016329c01d801b08de11b47878f0b0a16151c05b401780263c0c005808e802b004c781800b194e000426f807b1e11004e00083fd0026152c2238df725160002009c03b1b9a002c65380630002001c73c80111e0e021400d80130a4e3c4426a80151e1203dc00b803322e615947868dfd0856045c0f5871320f24234a2b883d0de20b941768f011dd63bc41f78323057e0b4c6e08d6a806700547848f0b07e2))))) (q (q (q (ReplayFast.packedGroup 6 0x34c408f86410c96000c0e48d7b1a9e4d2438c87e90ccd02de364934303f202dc1f44085877e04940e6813f077e020404280831c9a2fac182895b010a02040418e4d077e04fc80782211c7208bc7e08e4317d604943378329028104fe1df81250102021404186c7027e39347e08beb17824044721831504420ca471c814184da396209fc3bf039a0496042807f010635dc5528beb024a1b243638d9b202234ca092c07f010a020c6bb8aa51e5202cc6c240b780fe020c0598d7280eb01d405b8125010a020403a80b712d204fc4a98dff0fca1dec7048009114504fe03a80b712d20204042807f076a228c1dc8855027e070439490250ee6165c70485ad23b6238209fc075016e25a41dc8081010a020c09f85991f76165c28789630b5a171c2c381bf23b61b245f493911ca104fe03a80b7076a228c3f2877b1c1204961d688e0816f0ed435f91930b1602dc44989571236250428883ad11a638243ba87c5246a259a05bc6bf0b16464c05b87e50ef604fc70483ad024904fe05b87df0f8a2244443888d0a2e48d444b4125816e1f7c3e288cd1192144c91a88d4816f02040428dff1f7624f203ac00900ea228c1d688e11c121ddc3ac80b7076e21e205bc07f010640344ba4075801202dc03a83b710b101d600483b9107602148c9837111221af444688870c520b3c444889f00ea226c45f8896816f04fc1dc80b70282020403f8371075a049470483330eea1de43b1872d113222c40598dfa824b0dc4040807f024902de0a0808100fe0eb41b880b71c120496466813b11321f74092414182820eb442241419c120ccc3ba87631bf626ec0598840827f0ee409f83b7106d04fe1b8808100fe05040e1813f0e55050609d83b710cd04fe3e2808100fe070c39487731c1204968c983ad1192233409288d0827b042c8ca4137996229ca08ac93716c211a45e84007822a200c003868507b901ae0fa806a826718b414b412d84b6288a094c3b713b504962be9224824704ec1dc89ad1352048c4d1843b0afa106449f412394c604ec4d5411b89060db208ccbc50c7d01ce43a801880df1e6407386c705fe1a6202bc61322e21b12004c3bb02921afc0048019076a1af4314858906e22e245ca8a3d028a2e92028c429178d00fe18093da801f34aca48400982920ed400c86bf0d7a12bc2bc8629001213c40078073030a44b401f805700de0144841858b0b12060c067811915f20ebc2d083bb077a325c8ab850f18be0a1c092811b025901be0a486bf001e12bc01f805702fa44b435e8185001213c4314857900320ed41d78015232a162c2c483bd03062be41b086b1067e1a6433c812900de048c21485a504f101be89684f1098a01ba094d385074e1b22037c3bb06c20cfc35883af225a01cc27881290936008c7ea80cf10160a1c092812d00de1e8423d8133086e32d411e89c2826713e44d24129a81619941438125025a0cf408dc06f0a661e843e3847b0fe632d495789c280af0ce4a0d403f82921afc1bd8d6703063872007c149095e003c01f837b00ad00fe1b8803e80af052435e83af076a005448c800f023219f2007c149095e1af435f80570676003c57c8d2b0251015e00484f102921af400c83b500ae21d40598015001213c40a48019095e21d4059837b178d015e0a484af0d7e162457c403f867218648688e1c802b1a3c36382ff17c9003e0a484af001213c400c887501660dec35e86bf0b122f1c5b2868f0d8e0eec196943906be2efa004c1490d7a1afc2bc84af00320ed400486930d1a1b1c36282011eb613842c583bd001e02cc19c8a110776005409881830c3205dc0a7825516820e043c1803f231a236c287828d0a02193451985350f8e1fcc5188981146d00560a486bd00121afc34686c50d8e0ef41da800f07be0eec820858b095e3d6c00c8e1d043a2c9436b8c6f0236015c00a411b8776387459283b5007e005640d8884801f052435f85890d7a002434686c7001e00540bb943906ee00c400f8246801f052435e80090d1a1b1c35f858b0b121b141009291077a0ed4820800f095e0dec3148579003201cc0c19121225a0eec1b0880b023604cc0968419138504ce1378d3c825b27a456b89eb134e24b44c7411b88fe2fc43d087ef00de27a44bc89ea80df1f0c739900913e100560a486bd00121a3436283b5077a41040c384af06f61a4c1af867c801f414c1d78429089e347ca1c8bbd030d00260a484af00321afc08d800f1eb60024059837b0d7a1624096813300de07fc00a817702e2007c19f83610776455a037c06f166a2cf45e38cf319061a3c8bf8d050e32136417b86031dfd04ce09681490d7e12bc00c811b001e3d6c00480b306f61af41da81fb178e1a3c36382ff075e0fa2096c1490d7e16242c584af0032046c0078f5b001202cc1bd86bd02fa06140c183af02660cfc09683bd270904b60a486bf03061af40c2912d03ae0a0400c811b095e003c7ad8009016605f42c5858906f618a41dd84c5025904ce8968629095e0d841de83bb21060144262915718b21674140812d825a0494429412d935226944d38479135900260968008801f046c0a484af0d7a1afc00c8ded001e02cc19c8009025204b60c18874801f0ebc0074129872e2be2007c91902920ed400c84af02361af4362868f06f61b242fb85a10a7207e435f858915f2) (ReplayFast.packedGroup 6 0x1b1c05a83f282870514066814f02b2055494083eb028a03340a7815902aa050c270815282b305141908151029e0dec0668153021603920a9c153075a0ee45f4814502a2053c1bd80190c6200240668a15048a1afc8ca919306e200ec0ac87f501ca1f248968183239634dc4f34159a36e30fc7c28a5082ab241ca0888e682a7054400480cd048a1afc0a7837b075a061414f89130cf905462578144829f464c4ec40e5801205fa066c3b7028a23dc06680e50cde369c18a40e5877e27041b8814511ee0de400c80d1170218c400c8419001203fc53e40cd828a03340a784ff01ca034c43490e105be13020a7c43502a231e40a74151a55a28440df82ca829f27542e880e6819b0edc066414d8d1a1af2070c50525ba37b2066c1450d7e1af4066868d0d8e1b1410085892521033635f8145095e00640a6814f01c20c5406683e717c5053635e814502a2468c0669195002a10d405993e121c20dc40a641518d7e05142578019029f034492583710b12053600c8429028a12bc57c8875225a24346008bfb1d32300a0a2c3710032002455c8c170c6208fc8c9897b185d050e6f689070d91050618c88ce812f0dec04b413fa63219341628eb0825f101420686268253226c11f8c46824f16ec2de821680db04ec0364125922201f2036d36106ad00ee6168b0b012e2aaa009c00900d6021403580090dbe02cca0880130073035456488e68027413c0598f7b001201ac36f83ad016e004c09280b328220ee482782cd01aa19dc611804f076e045c28b85af0166013c4158245007201b45358b1d066600ea036c0b304b601b475081ff12c100e60598039070e304c08e4125801202cc03586df2822413c16680d50cee308c02783b70026045c41585170af2002405985af023a2c745138f850fda1f3400c411d870e28745618f850c5a3b743f68365108500e658e8b09144e00e45fb8f84822f02cc58b83871575035619087e081071b2436384ef0d1a1a3c56483f3042201ba035c0b30d7a1b243638083209e006434783150cf60344a0883f3042201aa068c6bf00120dc42c480d08107002404192810d921afc00985890b8604a456440bfa5d20a945ec93cb144d02de0598ad9070e29ca054c0b3153a0e1c57e408581522b32027c857022d004e0278013041626140428211023e047431c804f0026082c4c280850422239a027c985010a04740278013016600cc29c86c702f606140cf836d0ce6164c05b8019062a413c3cc80bf041a0dac21480171a3e48cc33e4085823a013c00980b3001200b400e802b005e032c06a80d701b249ec131834b1faa05c42238125231e1b1c891819f087a0efc00c91bb010904960599410823b02cc00486bd0dbe504435e80090dbe004c1058211023a047e371867101cd04764c283430d9216ec00486bd0dbe004c105821101ce1b8c02789850b1a1b1c03b91dd003211c43a8845a809f004c059800906e246c445086df0422082c02786c712261a249b890d681d7091413e404f841608448d886c700ee1a2431e40138012004c0278985016e006418a904f01a302fc1c38a7b14fe2a04062c0fb14f102fe00486df0d7a18a405980bd016603f456f8ae7117e2b8a05ec00914c2298c52f80fb14c902de00480838166020c0758a68810700241c38a84809f004c0598985009e1b1c04186bd0b1a2f6c3644083809e0edc0599411130a0ee41f9801300120c0463188b919e21a3c2c980cf0032020c05b81871ec605c42d48031003e049c465860d0c961f4205bc0b3001204743f38e5f177a02160598062810702cc295938b030e0164a0e8063822a0dac506404f876e26141f980130212013c2c68e170d79013e1f981091faa013c00f80b3130a062c4e88170802702cc00483710a3a1b7c1f983b9130a0edc36480130a821dfc5ed401380120dc436f85bb236216f410b806301a2004a031c00906e21b7c2dd91b10b7a085c00c8747075a14740598d9701ce1c7c08180831cd2061c8b98f6302e20d140188de1056a2f540598009279e357c03140838a3a14fc46b8fed0c7e290a040c3df23f63a241c2928c80fb18b49004075953a267c04a8a1c804f2aa439f8aba800701d401380090005009e1b8802680eb01d4013807d0e561f1400483711106464c47591cd11e501fe2d78fbb0a2e1ad421d857f0ab1000e0018075010201fc4258883113223aa03ec00300ea212a013c0751211000e03a83b3077e01f40408083010a438400180b70d921b140628d171ca602f42fb80271c4a047c00680be823f345c04080830cde4fcc05fc5cb1c9d02f605980810106392205bc003010a0efc0408083016e02f43638125017e047a092c3151209047e00486591a2e01f408f85bd24ae02843cc8904823f49f4a078742817b02040418003077e021405b8d17017a003472781d30ba6389205fc0b31c9102f604283bf000602dc36180830102395c05e86550102020c2f085e9072a4de4725860325fa38fa05ec0b71a2e438403e8081010616dc0e986550cae38942f480a5096e0f2c0ea8e4f025e173c2b18e50816f4384040807f1f822fac328864f0d8e08049c8850d180e166c05085c31a7235242b38d40800702141df800317d6193c36286c706ce4e42001c085039a438405f80bd00fe020c05b859f043e07ec6cd81b302da419c61c854b0d66)) (q (ReplayFast.packedGroup 6 0x1a3402040c984b629aa060c6c701821a62062cb91059a03141b88c0e818b00646188009155e106435e8629000e03fc1dc89f2817f2e245c1800914f208fc00380c5170a18b405f8add018a2e142eb85f100121fdc7438a78817f2e2c06280bf170903162578b8a8133175c31786b701321db43fd80bd24c24a0a05fc00914f22e0c11f80070bf22d8c4768a1123261afc5bf8af9087603bc7608b7322ee2fd40b5923306fe275443a40bd800e40c205bc03b01ce1e649ee400383be0bac07b8737000501fe50880e710d21dbc9164075942226cc45b8f9106064b3c4ec405b8d22044436386c504020bfc35791b10b8500ee33c8a8d0d2900ce1eb92aa806328d4013c3b11651000e00180c8800f01d401d80b30012004c13493b1006200d41149243000e016c0198a870b12009c296405b804e01fa003c0750166004c9d8822904d2179400483711156001c36f402780760024013805b150a02cc03a801304d20edc1e880190c5219cca048389007600240098075016609a49d882290bca22ac013889b15662a9c45f8ac080eb009c01d807506e201ea03ac03b004e01d48c9807a80eb02dc03a801307a2002402d80270166001c41a8635107e18e205bc03b0012016c314802711362a9c5598511003249c4560408fa872061a03fc009000d01d6004803b004e2a1202dc02700761af403d40278012009a027c89d15ee472a013c03b004e29fc54384af232600641b88a81018a29ea013c3b70166004c1e883d9048a009c2578371000e0dec4b883b907d60554454912d021604f403c86990d860e4432c804f2405009e12280b300260f4414f83d9004e18a401d80b71056016c4678675000e16dc08f89b907720d6444d80bf049a01d43708d5c80b718ec013c03b004e12bc4528d10804f02cc01382690025009e013803b00b60edc12286bd0ee220ac16692092461016e35e8a86808b237c73440278012009c01d80b314b9009e05980270076002453484af0d7e0dc42c480bc804f009c022403b804e1afc2bc806b070e0d34059803b15c60f448c9837115aa2c345808333077226ac35583b7141900ee00c86bd0c521afc1c380b3047e00ec2c5858901fa25ec56f403b869a00ec05984af06f601ac1e8829f07b20dc400383b712e2091448383b907d619f4896810b027a01e43de86c30722196424d804f885e131201dc23f00321af431483870166464c1b88b1112f62c1a013c0df069a001c06f8387016603341da8771070e02cc58e86311646004c1e883b715b2289c51d8b2110da34d463640078076001c35f802700b6013c28b83b90b5e00ec1c3899f00260f441e18143016d016e00386bf004e0e1c02d83b9133d016e00386bf004e0e1c3b8807f1d1e2b0c2078631037e016c50e87750fd6102203fc03b004e0e1c00386bf1552144c3b88ac3246a1f043b9805b80260f441e180b7026e4e1a013c0070d7e00ec013804f0d7e02cc06686bf008a02cc0da805b026238b4431405b808a02cc58e823f00260eb41e18ad9011e06546f34027800e1afc3b8857f000e1afc02280b3163a08fc3b88631118e001c35f87710a9600ec2d780271f6a3b8c5158c5917ea004c84191710d5e2032013c0070d7e18fc08e863a800f00ec2bc8027000e464c2c5805b0c5202cc03f8019162229a458d8b07047e10648e587c707721fcc4d785f30d4e1aaa03fc0b3095e01fc2d780f114be299452e886514c503c600c80b3095e01fc0788b031602175c3ea8333075a2b4a078c0b3095e01fc2d7813916321ad447f87cf0f86048c819407f80322c345878a6115fe08fc20c85d70a2647142f9405b800e162c01391930c5215e401d838700b612bc03f8019155a2abc54f84190bae1adc28991c7066e0eb4538407f895e006435c85af0a2e0e1c078812f157a096c21d807f207e12043e987ff0c16182432e85d50bb6194c44d412f8d720e1c91a84190f8e40743f9843b255e0edc50b40f195422a8c44e92b3207d016e00383870b162a9c0039193070e0064559803b0a2e009c31c8629158249c42f1889a800f001c1c380f1004e18a42bc803b016618fc31d8b1d023a161c584851324e2016c59080f315f904760598387163a04741db8a26823b0e1c059801307a2266456c8b21147603361dc89b0800f00ec003804f0a2e16bc022803b00260f441e180cc800f161c0138629007602cc31f863b15861dc44528aa90ae6226c08c866d276e4df40978839000d009e2bc8151076e1af43b8814515862874318811d0b0e2aa420c92af23c6009a08ec045076e20ac122803b009e145c2d786b9023a0b3400983d11332123c9748eae828b1af40a883b701660e1c3b88b1d0c62231c415824502a6161c0a2816e82a702cc46383b71056091401d804f0b5e3b945158c5900260f641e886af06262b642478b21017e3aba0a8c6bd0109051600983d907ae4f8410b89d6828704dc71040cd94e60ee47108137133d00ee066838700122adc01d83b5001e045a066c0b300762c5c0598143162900ee0598ae1070e002453e400f8286002453e919300320544007837b0012054c0a1803b06e203ec5c0400f819a00240a282450166285400c815102a618ac79287f70ed20d44197800f214e3b0421d919301022d2a007c00f15f1054e0a881431735053e35a8cae828705140a1853907b2) (q (ReplayFast.packedGroup 6 0x1fd481287b700ba47a40478141001204f20a2c009017a00640478141082e2a7409ec0a905122d144728b7c821300bc1bc80bd119e050410b80930b8500be00c808f0cea0074017808d019603648d185050212003c34a8633008e24e405e842d09f23e7a084c08f01b2032c28286750d2a023c06c80cb0a0a00bc8cd84470112468c567801d0c663f542c6885a811f413c04782ff027a05044678109037e051406c84e704e9051621a91230b850426827808f05fe04f4467867507d648b490e8109281209e4713839b2732159c1504109895e0024827808f05fe0fac4158245027a487419181090dbe006465480ba81a3024c05e408f8cea1a5c31980bd02821a6427f904f0a02233c004808f13aa0a748dd91b118e6170c4838092811f19d434b863302821a6427f904f0a0214347138047017a18a409e800907ae4ab436f808f210603f41718a1d051228b2047c6750d2e18cc508904f00120c2406b81410d3213fc280850d027a05fc06881bf05c623c45fa8f6f1186023a09ed04f028219d40438379225a04f434c89d5096e0c2418293b704f6011a09ed04f05fe0b7c1f590c0823332ac00c409380122a1c0498241037e28fa049cbb127c204f40a2886d062a07440d18e890126191408c863b26fa20fa0a2c04700121b7c5d8813d255a29bc54380190c624f2c21c8aeb065e0f7c926904f044e099209ec009150e2ec4598813d008e21b418a83c3028a1dd48b3829b0231051600487630dbe429a09ecb31027a003c0048a87176200642ec8145059a413c1e181510eea1d8c3f5879d233a17d40988aef171505460048a8716620ccc4be930f1396043c51f414580122a1c19980190c561b7c21c413d80122a1c5d880191a6a50242db8985008e197433a813d07860b3459892750c561fb44378773090242a40c99190827b011c0048a870766005c279813d1395043e0da8b2a81a30edc0f9810f077e0342087c3bf076e0ec40f9918f0426274c263810f084a03020a1c86f090a2df209fc52102c1017e010882500be131209ecbef1c2a2e2a094c87f0599011e0048129008e02f45d7889b24a228244c18083189e04f45ae90a70eca1d7c3f9877300fa0b345db88cf209e19d459083c3270e064c0ca800f0a3a19c42d480ef0cb2495a09ec3ad175d04de04490d9051e238a092c51d001d048631289d101cd045e37c800e821b15bc1244101942231e2062c7bb1bd502f65d38c49018a16c458e83b714aa002456180bd186e03ce69a80f3075a0dba05ec331000e37ec3af876b0a961ae44dc82cd017a0f0c18a40c5876e03145ec800917d6205c12280071d4903161d68ba6817314f45de409d8c221aca040ca1b02762932018c0e70a1a47e2011c021003e008c086834b0a5a1aca013c007171e2e54013803115be002453d80b9024202745c982891652005c040409d972a00c456f80270172284409080c5171e2e5c0048a7b047e23d492981d11d1231e40208f3f00322ca418790a7013a1d943f986dd08ae11a47bb40b9826e2e52018c117172a2e3c5cb88f506f204040624027972a2e5c0138b93017203140048a7b024a2e3c11f807d0fee1da48538030804f002453d8125146a2e3c5ca813702420a240134137972e23d41bc4125972a2e5c25782bf171e2dd45cb8b95018a049456f800914f617047c287f70ed2429c5948e8907662e4c4df8a5b026b0dc405f4125971e03142eb8121171e002453d8241238649ca08bc00914f5043601080230bd5030e31480c2801f003c1dc810c801f003c08683b9173d043608b810d001f003c5cc4117973e04360928009026e003c08b80b3075a464c0868c2b169e42ac09d89f8824b0edc1d68b51187a04d41668a5300122aec08b80b30482049209acc43176e045e09a8117188504e620d8a490a6d045e09c8135187a0edc09a8a53162e0904004811723ea1d943f980190c62026c8dc8c05074a310209cc009157604d60048135026f003c55b4135801e04348c98c2b162a27e409d8007238104361b88c1481ff09b400040fb800e0b6c14a40d1821a084a04bc183030a44b469e4075983e1af403a80970c66307204bcb0100122a8404b8c1880eb307c8c98947183a1af43198075017d020e003808300320344318841901fe281c8c989f5095e03ec50140ff801203fc44d40d1803210640048a09233e226c02381290bfd020e0688c270012226c35e8083160a309431980971841020e4a583d501063092068c0bf175e48f4004889b175e2eb44e380d110d603fa068c019095e0342097c23f150d048e32f894c823f3214133411d8d6236a4a0792f480a30eb400c811d01d21afc0288f5b00120dc40c2817b085221d41db80b3048a0dec031411d80a21af445b829f0d8a14e431c82110f31014629c86e300a21b1445b86c90d0e4374108811c80a31b8c29c86bf00a202c46cb82630aba00b41088371023e16ca058cc8f0d79014635f805107aa058a028c53900a2413c00986c72502447c05886bf001200b400e802b0b0a0d2c35e843d0c26061403940518dc614e486e8211023a04d435e860f00321afc2578503030a0dc4028411d8012039ca09890682232d5c1208a7281fb4c6409f82c11af9012e122804a81ef1a3407740f189d2002432c84a081df1b1c1ac87fc81bf47d48538ad0819b15fc81f40418d26) (ReplayFast.packedGroup 6 0x12f404f803da70210ba018c4ff01ed004e1dc80290d7a00340148be900620edc1b7849d0012004c02886bf005e0974062868d225a10a400c8589030600fa018c013005210a400c8051005e0dec35f800d00120edc1b786bd0b12036c57c869900560fcca1c86c303fa4e2c8098052802700a418e83210d7a33c41f586c6801b00a435f805912e2013c00986c70122003410b9090801b01640048245005e0dec009800d015100ae1228062802700a42c580290d7a01640148009005e0174006803d18ee09141bd867b009e25c401580e708522be400c80310d1a1a3c03b811510ea2834009836b0d864e2c7b185aa80ef0dec8968079118a168c361806b000203f4486812d1495013e02e800d007a2f9c2de85a6807f0a1c0278007121900f60048659022500ae014800d085201640178009005a007401580cb0122466c1a5860501c200647ea806b10e90036891803f00520534014803f0a0212b401e800900b20f04018805d0d8a1464122800d00120f042dc807701ca061435f4077801216f41e080771ec6087c49784c30ea2061a03bc1d719f60392006c1cd001a0294477403d80ee00f201fc059006201744b8802f0012196c01f86990cf60dec122808b077201dc06780a1079a027c1f988c50d8636c42d240a1807e1a64014865b011601dc06786bf005e0ee41868d1f00b20024122837b0cf600c402e832b102202846d885a50d860352050c0cf2716231403c8a8e811701640048245005e0dec32d80310782022c29c8be70342231499780a50989022e0048059078200a401f86990cf6196c02e897101ce168482280a1270209d43318209250e2ef462a403f8cb625c401f806f0d1e03bc5f2406f8d7a00a202cc05900520edc004803100ba25c4017808b0cb602b41bd867b016a01bc07385a1014609d419582e30cc63dbc111888e80df0efc067853902962f9ca4585bd034a1694053908300dd029e17180a71189022e1db808b062e1a445f2408b80b2140401483b700120efc481802f006201741bd86bd0d1a1b145f285bd2082035c04582e3014e12dc4628db111dd022e00490831ede05c4037851d04460432037c0091c8a061a02cc059006225c401780e117ba0e0c085810505c60edc48f8be50d1a435a02cc06f005e002405680c500b101be02e802f00120efc28e814b1b624db42d2811d115501662148019015a0174004806f23762fd47b782e1022631dc04590831a26016406783bf1b361c52045c08b17ce0efc0d540ad90121a6418b8be480b300a40048f6f17ea46ec2148019005e420c73183b71a260efc2fb805900d6037a045c8751a9a004a037c429003200c44b883b70116021c8968875002617dc03785392916061c1df842681170edc01482e3062e02d45f2403180ba00a44b8802f0012022c413916517d608b415e852b0a52147429183cf0042088415680ad0d8e1b242de86631b3600c41df815705b209d421880c900d6006443a810701bf0a1c486804f93ba27844d289df009e278a064c08b086a0322056c05d104e14745f582bd055a0884010852922ca0edc5f280ad05a20b6421784c501931a347a540ad80ba209c5f582bd055a0edc5f286c31e5214a408985a680bb25c433791a303a20c542de805d10fa314c3298031060a301c2fb83b7273101760e885bd062a468c4b886ad00ba00c4064939080bb07442de8315078e02b48ca805d01c203261db85f6815b0fac848405d801209141e3805d0cde02a612e867c811f090485387650ebe20143b98071866602b202ec02f17fd01162db800e8053002405e802910560edc0974029817a00bc16680290eca1fcc6ef8f24805302f401782cd0bae00240148047008a03245358a73000e18b435b83370be23b7454387ed076e03cc3b587f9156a0dcc2a9861e808b02f4003851f008900a601782cd005218b400393cb008b429c56c4029805e0b342eb8009019229ac53980070c5a1adc19b81330be203ec76e8a8701ea1fb41db876b0ee61fe450e802906e6245430f8a910aa6048a017c0090cea233c827808f005e01741e883d5003201c425780bd048a20ac0748629008a03cca048047001e497c2ec91b70fda1fd43fb88010f6e1da40548417090a46ac75a84b125d20b0c04d8a2681532a7405480de808b011433a802f0d310116038904f00ba0f441c684af0012500c0a086e307aa023c4678369122e0ee423e811d17b6125c2c688df008a061c9c1874a81d319d4017869680e30edc02ec675011e413c467805d276e178420e8d3500e101760478675005e017434b86330d32233c96e810500320ec400486df017a138451780e904660b8c0df882722ca23c2074cb7d150e253c598405d805e19d402e80e90d3618cc48540e980ba0364065808f0a0901760178675011e413c467805d0d3202e61c1891680bb006400484af0dbe20ac05e808f048a00bc82788cf0cea017407480b90c623b2205cc0090dbe006433e86110c2e4f14115840101723f1454a818680bb006434d80bb0c2e19f2017c30f0282233c33a8019005e0174a0481270b7610d42578109071a3a244dc4109811e002405e86df1056011c5be841721aa1fdc3ad8769150e28fc85388f916620ecc4e5405d801e413c467802f04ae006404785ad0cea002434a83790c5202f408493e12772011c0a288bd0fda)))) (q (q (ReplayFast.packedGroup 6 0x5400486c300161a3c346801b06f600840bf80070045000e00f801d002600041f186c5000603648c985c28007007c362801b003a004c00083e107c600ac8c98c5909ea21a2000c6c9062a00b400e8013001600bc363865d0d1a00c40678a6f03ea00d408f803300161a3c346802b003600bc004806b15f21afc122800100ce170495c8e6f1d7a3b147588ec1012e03e42658002806b002c346865d06e200ce007801b001200ac0058629008e02f44158143194621ba018d2810b86464c01580d0805b00bc0fd8315002900ae00e83ad00250076005802f00561a3c01683d50c761afc1f9817b003900b600d8009064900ae004801b0d8e0f7c7c883c08053105c04a8068804b170c62c80d900fd008e1228185012e24ec0304021805e002c35f863a803b2844017899a803700bc00e8021037e008c9d5801d0cde07448d180210016008c020802b037e0c5423e8e890036009446b80290ca24f22015c6ad0bf900a600e802103a2006c16a80232346002c02083150172051a012c01d062a468c010802303a2138400580411ffe02e433780250ca6301c8bd8186804b006c00e80210046468c0058041037e074423e8a111d1200bc356865128164e743ab401b803a008401191a3001601040df81d1062a11f400c8a110d5e04142708fff01721a4c74480b30cde18a4017800910fa0b8c6b281970d5a08cc8bb9127008600942a3801a804b1ab4461816726ad008e0e891a30cde465406082d109ce359200dc81b003626d44ce89fb10461b6a00dc429003202cc00080550035007600e80218762004a00ec01d003f002c017863a803b0ec450880b3001600bc00c81bf15f20dc435f8579004610a400e800f17d2036c181849d10ea44b40be8097121a0e044ef89e313c2277419785af10bd00760df8371004610a40178af9003202cc4b8801f003a032c2828fd510e9007e0df8371004610a40178af9003202cc010801f020a264443a401f804200a44b8800b0762007c0df8371004610a40178af900322844059802502161a3401591fd005a45dc838827a805b2d04171822b22ca03fa015c009006a2fd415e82e2804b0084067802906e210a435f801907622844059802f001221d4060817d13361b0c1c8849b006a2fd44124023837e0dc4005829d0082008c4b8802900420304051805f098a1cbc88d402380160dc414e8041142200bc181816b0046028c16f8868804709d48708278803f0ec400480471136007c1b88082803f011c0598b5313fa0dc48c98c1b0f4630ca005c6bd10da008c00980b3008e02f4015800b003e2cc40478a3e803f008c00980b310da00ac00f80251029002e004800b07722a1a005c0090056008c43692e914e62fac005800f005e2fa44cf81951bbe3952015c009076e2a1c011801301660edc4368047017a002401782cd003218ac11f802c804b1af4018886d0046004c05980bd003e00949f08ead042e024a012c0310056009405e886d008e002401782cd156a046455440258046004c059886d017a011c005800f004a02f40048033145a2d244db8b4d022201b2019c08f149e1fc44ca40258046004c4368047001202cc1dc8024806321b4018402b90da00ac018c02300260edc059802f00121af416680bd008e18b45988289150d00b65988d61150d00ae35e80090046004c059802f003e00ac7c889130d2209144158ddf1dc2174c73a402b8d7a02f4049802d005600ec02d402d8046004c50892268057008c009802f0166006457c8a408017008c0098a11005e00244b8800b0a3a46c401080cf005a1c7c18f802a805b008c009800b2362104c017813f0042033c50889d70a3a00b41db83bf0d3a502c278848100320dc45be8129174d00b601180131422002c28e802f273a00243aa8f4a80574e740754025966228fc0478a86804325c45088120803f002402380bd10f6238c04788a48017008c009886d0166002400581bf00421af486c88e3008e02f414488a48017007c0118013005e002401294091d5a466c291865d0d2202dc08582450015009601090d9010e008c4368beb003e0024122802b004a1af443d402b8d220122010c01f0046004c4b88a11005e284c01586c90b7a275401080b68057008c0098a11005e0f9c31289d50043042c00c93ab08522e34579401f8046004c4368971142200bc34a869d005a00c42db85bd016e1c7c081801f25b64e74a138021006a198c5b582750861007e004802300261a74015802d12e200c42de8a11003d00c6011801312e21a74016811b001200ac05982450d7a20ac030402d8046004c436802b17d61a7434a802d116e4c5a016c0b30d861af409b402b8d3a1a540118013142200bc0148089005a023413285a70b521b0c9694029863e25c431289d10869008e1d8802f075a002402686bd1bbe012a00fc71f01d500560d68fbf02564062009c06f001b00a4009800d12460024017802b003e008c08f8411002a006457c8fd50d1a2f1c004803c8053464c014402b86e200a200ac0130029007e009800d071d004e01486bf0b1600bc1bd8033053e002400983b900de0064018803901a6038c870867927c237b494084eb10d2202486e803f097e44b4055802b003e50e201fc0090ea24e045de844f17ad00e614f801300de00c40068033001203bc33780f10d1e00e41ec87fd04ea) (q (ReplayFast.packedGroup 5 0x2e00183b7000201ec00f81b5003a0ccc0058001181a46f452c8c29004202f200fc00307720092005c001002e30ec005800d8772000a005c01d0002002c199801f0056303401280230cd60034023401f803e00ae1db8002803f000400f8c0d004a0254011401f824a1bdc0008009010a007a00ec01d00022d7a014d3c101390086120841b06aa482c3b387c90271005e825801714ce031c0988e8f081e412c0108001037e02f4014807b0e762962014c0bd256a2b3490a8b22804b0004505402186e20082011c00114b10086000858707a62ec2006c00d0005007e57a85031b0d003652c80bd075a2d7c00687650fe601f416693bf15ea030c1da863f0a0620ac1228ee0803b0eb400140178002357a007c017008a003a00cc4510031006e22b8018801f169400740178a46003a00ac0070511004e0038dfa801b001c976400b800201ea001cbb10003004c0018001021e002c00680b30006005c5988009150e00bc1668629147e02f42eb8920800700041df800b000200bc0048245000602cc5088013002e170400a801b0786007433781d112b6112400f8b2d14fe429c3af877322ce0a6c205939d100d007e00f802f001600040018a110026005c00a801b003a0744337895b09ce12042d683e72346112400485c10166091400c862923fe0084518810100821c7c05d40218e123e143e787f50fee1f243b48dfb214e0d5c3548131246a033405f92891651007e0058001000628440098017002a006c00e866f12b612040e883e7001200648ff8a7701da464c012401d878600242e080b3048a0ae400e801f14da283ca0a889a803f18a400485c11e4a1fdc3b487f50f9202cc00c83510d5248d409a401d965a29fc51b8ba306660374853401b8006004c00b80150166002436383150cba006c5968a7f146e00dc5d1401b8026005c18a86c70cba005400580090b8218a479287ed1002006c5368065141d006e0058003002600240598629002e170400a8f250fee1da43fa87c90d8e197400c90a706a228a4354814f246a2ca482580be802f0ee400040158006004c059800b000218a401780090b822a044808ba1165e005436d8315081e1ce41f38b7900fe0104822401595022e8459782891751004e1d98000800700041d98012800300bc004801b003a004c0158001002e0064001801506f609145d085c113862b8c51b84f9012a096c74f8e971ab50056001801d0026000400b802b16ed000e00c801d0026000400b802b005e00240018a7716f2026456d40038032007400d8009005600bc0018997141e00a4540400381362b9450f802913410006017801d002600041f180030cde) (ReplayFast.packedGroup 4 0x4c0588617001a3b0475f801b1929004e000801f076a002c11d8080801f000c0058007001e00048c98c11003e0eb45a38333076e293435e86290d7e15e403a823b00261c2436d87650b921f3c00c87f30d3e17c2007c003003e007435e8629075a000435f857902761a8c00786a70d520cbc1998a8b0a6a3e4432487c70cba093c05887ff0c0e2d62007c003003e007409d83ad0d7e15e4523835310d61d7c3b387730f9240cc7918001003e2d540078c34803b000c35e862900020ee400e89ff0006002c00089ed003e1afc2bc886b20121f1c3f98945076e264a00ec001077200744fb40218006000442e401f803e0ed40008ac0803f000400183b5003e002c00e86bf0af22acc553851110d614cc3e387f308120edc50d401fa47a000a00ed1930005005e9228502802b1af4001400da7aa098a005c3710005001635f8003800600040578005008e0ed41db882b017a00046af8beb048a18fc75792e9002a2d7a002c00b001a000400e80170c7e001200ec3b500024e941db882b00f6001c16680bd0bae17c43fb8769214e0eb45af400d8002000c1d68003076e002c6148b5f001a282c0a487b3017a296456692b50f3a1d943af8767100a40943b9872d0f9201c47918e77008e007c61d400f808a0074007401f808a045a00ec2610d91))) (q (ReplayFast.packedGroup 2 0x60038003076e002c1d686bd00020ee41da86bf004209140068e5f0302060c5de919300ae01cc3a383f30cfa2a3401486151f82005c20586c4801b0ed41db8245001e00740068ddb00263b12006c0210dc60edc00085030e8e00348969053093d003600183b5076e008412286e3003a1af400580110cfa) (q (ReplayFast.packedGroup 1 0x4401785790c52003c435823f000d00060108009005e000454240038b12000a008c001004d003e0008ba4801b162c001400b800202fa003d2692011) (ReplayFast.packedGroup 0 0x50002003400540018042000400a80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35592 : (runProg 6 (evenMask 217) (s35592,get4 s35592 0) p35592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h76 h84 h92 h94 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s35592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R Z5045 u60 60) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z7222,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4262 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z981 20),(R Z5347 u32 32),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1871,Z6773,Z1871,Z1871⟩,⟨Z2864,Z7437,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R Z4452 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5467 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,Z6874,Z2072,Z2072⟩,⟨Z3386,(R Z7588 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z585 76),(R Z4712 u56 56),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5609 u32 32),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u48 Z2253 48),(R Z6993 u92 92),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3609,(R Z7754 u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5210 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1737,Z5779,Z1737,Z1737⟩,⟨(R Z2660 u123 123),Z7293,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z288,(R Z4306 u60 60),Z288,Z288⟩,⟨Z1028,(R Z5376 u114 114),Z1028,Z1028⟩,⟨Z1923,Z6805,Z1923,Z1923⟩,⟨(R u57 Z2940 57),Z7498,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4492 u100 100) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z5504 u60 60),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z7616,Z3445,Z3445⟩⟩,⟨⟨Z629,(R Z4953 u32 32),Z629,Z629⟩,⟨(R u94 Z1479 94),(R (R Z5638 u32 32) u114 114),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2339,(R Z7043 u92 92),Z2339,Z2339⟩,⟨Z3653,Z7806,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5247 u100 100),Z882,Z882⟩,⟨Z1788,(R Z5833 u60 60),Z1788,Z1788⟩,⟨Z2719,(R Z7322 u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z312 7),(R Z4358 u56 56),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R (R Z5405 u56 56) u114 114),Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6829 u92 92),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7524 u92 92),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4559,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5529 u56 56) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6925,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3503,(R Z7689 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4983 u32 32),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1547 94),(R (R Z5661 u60 60) u100 100),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u127 Z2446 127),Z7077,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3707⟩⟩,⟨⟨⟨Z88,(R Z4208 u100 100),Z88,Z88⟩,⟨Z958,Z5318,Z958,Z958⟩,⟨Z1827,Z6732,Z1827,Z1827⟩,⟨Z2838,(R Z7360 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1119 94),(R Z5435 u32 32),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2012 71),(R Z6847 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩,⟨⟨(R Z517 u12 12),(R Z4614 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5587 u32 32) u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2220,Z6951,Z2220,Z2220⟩,⟨Z3564,(R Z7734 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R Z5006 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),(R Z5683 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2544 121),Z7139,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z5052 u60 60),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R (R Z5741 u60 60) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z7251 u92 92),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4271,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z985 20),(R Z5352 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1894,Z6782,Z1894,Z1894⟩,⟨(R u127 Z2869 127),(R Z7448 u92 92),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4463 u32 32) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5471 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u112 112),Z6883,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3413,(R Z7592 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),Z4921,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R Z5614 u32 32) u56 56),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u76 Z2278 76),(R Z6999 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3620,(R Z7759 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z5222 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5786 u56 56) u60 60),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2666,Z7299,Z2666,Z2666⟩⟩,⟨⟨Z293,(R Z4318 u32 32),Z293,Z293⟩,⟨Z1047,(R Z5380 u60 60),Z1047,Z1047⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z7505,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4506 u60 60) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,(R Z5512 u32 32),Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z6899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨Z644,Z4957,Z644,Z644⟩,⟨Z1487,(R Z5643 u32 32),Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z7055,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,Z7815,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4069 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5256 u60 60) u100 100),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1814 u100 100),(R (R (R Z5860 u56 56) u60 60) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7333 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4375 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5412 u56 56),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6834,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7529 u92 92),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z476,Z4570,Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z5549 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6931,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3517,(R Z7693 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4988 u32 32) u56 56),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5667 u100 100),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7089,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z5324 u56 56),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,(R Z6738 u92 92),Z1831,Z1831⟩,⟨(R (R Z2850 u56 56) u63 63),Z7377,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z334,(R Z4430 u32 32),Z334,Z334⟩,⟨(R u7 Z1135 7),(R (R Z5440 u32 32) u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6858,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z523 76),(R Z4643 u60 60),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1347,(R (R (R Z5592 u32 32) u100 100) u114 114),Z1347,Z1347⟩,⟨Z2228,Z6957,Z2228,Z2228⟩,⟨Z3570,(R Z7741 u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R Z5015 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R (R Z5694 u100 100) u114 114),Z1600,Z1600⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z801 76),(R Z5196 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1717,(R Z5758 u56 56),Z1717,Z1717⟩,⟨Z2643,Z7260,Z2643,Z2643⟩⟩,⟨⟨Z263,Z4279,Z263,Z263⟩,⟨(R u20 Z989 20),(R (R Z5357 u100 100) u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1902,Z6794,Z1902,Z1902⟩,⟨Z2914,Z7489,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),(R Z4474 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1194 20),(R Z5478 u56 56),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2086 57),Z6887,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,(R Z7596 u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4931 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5620 u32 32),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z7012,Z2310,Z2310⟩,⟨Z3637,(R Z7764 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5236 u32 32),Z859,Z859⟩,⟨(R Z1763 u114 114),(R Z5802 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u20 Z2682 20),Z7307,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z297,Z4331,Z297,Z297⟩,⟨Z1058,Z5386,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z6813,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7512 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4532 u114 114),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5519 u32 32) u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,⟨Z3469,Z7641,Z3469,Z3469⟩⟩,⟨⟨Z650,(R Z4964 u60 60),Z650,Z650⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5650 u32 32) u56 56) u60 60),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u48 Z2403 48),Z7062,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3671,Z7828,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z918 20),Z5288,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨Z2764,Z7339,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z321 71),Z4387,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1104 94),Z5420,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1990 7),(R Z6839 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z481 76),(R Z4582 u60 60),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5564 u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,(R Z6936 u92 92),Z2198,Z2198⟩,⟨Z3524,Z7705,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z690 94),(R Z4993 u100 100),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u127 Z1583 127),(R Z5672 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z7108 u92 92),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4235,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z973 20),Z5331,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1835,(R Z6754 u92 92),Z1835,Z1835⟩,⟨Z2854,Z7404,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u32 32),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5445 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,⟨Z3373,(R Z7578 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z545,(R (R Z4682 u56 56) u114 114),Z545,Z545⟩,⟨Z1364,(R (R (R Z5596 u32 32) u60 60) u100 100),Z1364,Z1364⟩,⟨(R Z2238 u123 123),Z6966,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3582,(R Z7746 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u71 Z736 71),(R Z5023 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1646 94),(R (R Z5699 u56 56) u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7202,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5204,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R Z5774 u114 114),Z1726,Z1726⟩,⟨Z2651,Z7273,Z2651,Z2651⟩⟩,⟨⟨Z269,Z4295,Z269,Z269⟩,⟨(R u20 Z996 20),(R (R Z5361 u60 60) u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1919,Z6799,Z1919,Z1919⟩,⟨(R (R Z2928 u118 118) u128 128),Z7493,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4480 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R Z5494 u114 114),Z1217,Z1217⟩,⟨(R u57 Z2102 57),(R Z6891 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3428,Z7606,Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4940 u100 100),Z621,Z621⟩,⟨(R u94 Z1474 94),(R (R Z5626 u32 32) u114 114),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7038,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3645,Z7798,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨Z869,(R Z5242 u32 32),Z869,Z869⟩,⟨Z1770,(R Z5809 u60 60),Z1770,Z1770⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7314,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z5394 u56 56),Z1073,Z1073⟩,⟨Z1957,Z6818,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z7520,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z458,(R Z4548 u60 60),Z458,Z458⟩,⟨(R u121 Z1265 121),(R Z5524 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6919,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3473,(R Z7650 u92 92),Z3473,Z3473⟩⟩,⟨⟨Z654,(R (R Z4979 u32 32) u100 100),Z654,Z654⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z5657 u100 100) u114 114),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2440,(R Z7072 u92 92),Z2440,Z2440⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z924 20),(R (R Z5310 u56 56) u60 60),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1823,Z6719,Z1823,Z1823⟩,⟨(R (R Z2770 u118 118) u125 125),Z7347,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4403,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1110 94),(R Z5429 u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),(R Z6843 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z7552,Z3323,Z3323⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨(R u94 Z1319 94),(R Z5578 u56 56),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2210,Z6941,Z2210,Z2210⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z4999 u56 56) u100 100),Z705,Z705⟩,⟨(R u127 Z1589 127),(R (R Z5677 u56 56) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2512 57),(R Z7131 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4247 u60 60),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z977 20),(R Z5342 u32 32),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1839,Z6759,Z1839,Z1839⟩,⟨(R u127 Z2859 127),(R Z7413 u92 92),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4446 u32 32) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5451 u56 56) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2041 48),Z6869,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3380,Z7583,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z577 76),Z4694,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,(R Z5603 u32 32),Z1381,Z1381⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,⟨Z3595,(R Z7750 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R Z5030 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5705 u56 56) u60 60) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7209,Z2613,Z2613⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z5047,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7242,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),(R Z5348 u32 32),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1873,Z6774,Z1873,Z1873⟩,⟨(R u127 Z2865 127),Z7438,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4458 u32 32) u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5468,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6876,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3388,(R Z7589 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z587 76),(R Z4716 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5611 u32 32) u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6994 u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3610,(R Z7755 u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5211,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,(R Z5781 u60 60),Z1738,Z1738⟩,⟨(R Z2661 u123 123),Z7294,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z289,(R Z4307 u60 60),Z289,Z289⟩,⟨Z1030,Z5377,Z1030,Z1030⟩,⟨Z1924,Z6806,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7499,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4494 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R (R Z5506 u56 56) u60 60),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2121 121),Z6896,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3446,Z7618,Z3446,Z3446⟩⟩,⟨⟨Z635,(R Z4954 u100 100),Z635,Z635⟩,⟨(R u94 Z1481 94),(R (R Z5639 u32 32) u114 114),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7044,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3656,Z7808,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u84 84),(R Z5248 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1790,(R (R Z5835 u56 56) u60 60),Z1790,Z1790⟩,⟨Z2735,Z7326,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4360 u56 56),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5406 u60 60) u114 114),Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),Z6831,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u127 Z3257 127),(R Z7525 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z466 u12 12),Z4560,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5530 u60 60) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6926,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3505,(R Z7690 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4985 u32 32) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5663 u100 100),Z1553,Z1553⟩,⟨(R Z2449 u112 112),Z7082,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z5321 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1828,Z6733,Z1828,Z1828⟩,⟨(R (R Z2846 u56 56) u63 63),Z7364,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4416 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R (R Z5437 u32 32) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z6850,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,Z7562,Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),(R Z4615 u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5588 u32 32) u100 100),Z1341,Z1341⟩,⟨Z2222,Z6952,Z2222,Z2222⟩,⟨Z3566,(R Z7735 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),Z5007,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1595 127),(R (R Z5684 u56 56) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2547 121),Z7145,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z790 76),(R (R Z5054 u56 56) u60 60),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),(R Z5745 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2638,(R Z7252 u92 92),Z2638,Z2638⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4274,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z986 20),(R Z5353 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,(R Z6783 u92 92),Z1897,Z1897⟩,⟨Z2874,(R Z7451 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4464 u32 32) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5473,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6884,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3415,(R Z7593 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4924 u32 32),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1447,(R (R Z5615 u32 32) u60 60),Z1447,Z1447⟩,⟨(R u76 Z2284 76),Z7003,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3632,(R Z7760 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z5223 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R Z5790 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2669,Z7300,Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4322 u100 100),Z294,Z294⟩,⟨Z1049,Z5382,Z1049,Z1049⟩,⟨Z1937,Z6810,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7506,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4508 u60 60) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u84 84),(R Z5513 u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2128 121),Z6900,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7624,Z3454,Z3454⟩⟩,⟨⟨Z646,(R Z4960 u114 114),Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R Z5645 u32 32) u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7058 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,Z7817,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u114 114),Z5263,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1815 u100 100),(R Z5864 u60 60),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2757,Z7336,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),(R Z4376 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5413 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7530 u92 92),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4576,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1282,Z5551,Z1282,Z1282⟩,⟨Z2189,Z6932,Z2189,Z2189⟩,⟨Z3519,(R Z7695 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4989 u32 32) u60 60),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5668 u100 100),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u48 Z2463 48),Z7093,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4220,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5325 u60 60),Z969,Z969⟩,⟨Z1832,Z6740,Z1832,Z1832⟩,⟨(R Z2851 u63 63),Z7398,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5441 u32 32) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6859,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z7568 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z525 76),(R Z4644 u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1349,(R (R Z5593 u32 32) u100 100),Z1349,Z1349⟩,⟨Z2230,(R Z6961 u92 92),Z2230,Z2230⟩,⟨Z3572,(R Z7742 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1634 94),(R (R (R Z5695 u56 56) u100 100) u114 114),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2556 u114 114),Z7185,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u112 112),Z5198,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1718,(R Z5759 u60 60),Z1718,Z1718⟩,⟨Z2645,Z7265,Z2645,Z2645⟩⟩,⟨⟨Z266,Z4283,Z266,Z266⟩,⟨(R u20 Z990 20),(R Z5358 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1903,Z6795,Z1903,Z1903⟩,⟨Z2923,Z7490,Z2923,Z2923⟩⟩,⟨⟨Z386,(R Z4475 u100 100),Z386,Z386⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5479 u60 60),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z7599,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4934 u56 56),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5621 u32 32),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7015,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3641,(R Z7765 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5237 u32 32),Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5803 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2697,Z7308,Z2697,Z2697⟩⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨Z1064,(R Z5387 u56 56),Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),Z6814,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7515,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z446,Z4534,Z446,Z446⟩,⟨(R u57 Z1242 57),(R Z5521 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6909,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3470,(R Z7646 u92 92),Z3470,Z3470⟩⟩,⟨⟨Z651,(R Z4967 u100 100),Z651,Z651⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5653 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u48 Z2406 48),Z7063,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3674,Z7844,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z919 20),(R Z5290 u60 60),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1820,Z6715,Z1820,Z1820⟩,⟨(R (R Z2766 u118 118) u125 125),Z7340,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4391,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5421,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6840 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,Z7544,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z482 76),(R Z4583 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5573 u114 114),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2204,Z6938,Z2204,Z2204⟩,⟨Z3525,Z7707,Z3525,Z3525⟩⟩,⟨⟨(R u94 Z692 94),(R Z4994 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1585,(R (R Z5674 u100 100) u114 114),Z1585,Z1585⟩,⟨(R u64 (R u48 Z2474 48) 64),(R Z7118 u92 92),(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3721⟩⟩,⟨⟨⟨Z141,Z4236,Z141,Z141⟩,⟨(R u20 Z974 20),(R Z5338 u60 60),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1836,Z6756,Z1836,Z1836⟩,⟨Z2855,Z7405,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R Z4435 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5446 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2031,Z6864,Z2031,Z2031⟩,⟨Z3375,Z7579,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4684 u56 56) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1365,(R Z5598 u32 32),Z1365,Z1365⟩,⟨(R Z2239 u123 123),(R Z6972 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3589,(R Z7747 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),Z5024,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R Z5700 u60 60) u100 100),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2584 u58 58),(R Z7205 u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5205 u56 56),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5775 u114 114),Z1729,Z1729⟩,⟨Z2652,Z7278,Z2652,Z2652⟩⟩,⟨⟨Z270,Z4298,Z270,Z270⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨Z1920,Z6800,Z1920,Z1920⟩,⟨(R Z2929 u128 128),Z7494,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5496 u56 56) u114 114),Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6892,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩,⟨⟨Z623,(R Z4946 u114 114),Z623,Z623⟩,⟨(R u94 Z1475 94),(R Z5627 u32 32),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2332,Z7040,Z2332,Z2332⟩,⟨Z3647,Z7799,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z875 20),(R Z5243 u32 32),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1773,(R (R Z5814 u56 56) u60 60),Z1773,Z1773⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7317,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4346 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z5395 u60 60),Z1074,Z1074⟩,⟨Z1963,(R Z6819 u92 92),Z1963,Z1963⟩,⟨(R (R (R Z3118 u122 122) u123 123) u128 128),Z7521,(R (R (R Z3118 u122 122) u123 123) u128 128),(R (R (R Z3118 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R Z5526 u100 100) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z6920,Z2164,Z2164⟩,⟨Z3477,Z7662,Z3477,Z3477⟩⟩,⟨⟨Z657,(R Z4980 u32 32),Z657,Z657⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5658 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u127 Z2441 127),Z7074,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z926 20),(R Z5314 u32 32),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1824,Z6720,Z1824,Z1824⟩,⟨(R Z2771 u125 125),(R Z7356 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4404,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1113 94),(R Z5432 u32 32),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1997 7),(R Z6844 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3324,Z7554,Z3324,Z3324⟩⟩,⟨⟨Z506,(R Z4598 u114 114),Z506,Z506⟩,⟨(R u94 Z1320 94),(R Z5579 u60 60),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,⟨Z3534,Z7720,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5000 u60 60) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R (R Z5678 u60 60) u100 100),Z1590,Z1590⟩,⟨(R u57 Z2518 57),(R Z7132 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4248 u60 60),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z978 20),(R Z5343 u32 32),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1842,Z6764,Z1842,Z1842⟩,⟨(R u127 Z2860 127),Z7417,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4448 u32 32) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5452 u60 60) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2048 48),Z6871,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3382,Z7584,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z579 76),Z4695,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1384,(R Z5604 u32 32),Z1384,Z1384⟩,⟨(R u48 Z2243 48),Z6981,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3596,(R Z7751 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z5042 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5709,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,Z7210,Z2618,Z2618⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 Z762 48),(R Z5049 u60 60),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u65 Z1698 65),(R Z5730 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z7243,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z983 20),(R (R Z5349 u32 32) u56 56),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1879,Z6779,Z1879,Z1879⟩,⟨(R u127 Z2866 127),(R Z7446 u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4459 u32 32) u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5469,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6877,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3390,(R Z7590 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4722 u56 56) u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1393 u123 123),(R Z5612 u32 32),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2271,(R Z6995 u92 92),Z2271,Z2271⟩,⟨Z3611,(R Z7757 u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5216 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5783 u56 56),Z1743,Z1743⟩,⟨(R Z2664 u123 123),Z7295,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z291,(R Z4308 u60 60),Z291,Z291⟩,⟨Z1032,Z5378,Z1032,Z1032⟩,⟨Z1925,Z6807,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z7502 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u84 84),(R (R Z5509 u32 32) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2123 121),Z6897,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3447,Z7619,Z3447,Z3447⟩⟩,⟨⟨Z638,Z4955,Z638,Z638⟩,⟨Z1484,(R (R (R Z5640 u32 32) u56 56) u114 114),Z1484,Z1484⟩,⟨(R (R Z2344 u110 110) u125 125),Z7047,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3658,Z7810,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5254 u100 100),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1791,(R (R Z5855 u60 60) u114 114),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z7327,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R (R Z1976 u110 110) u118 118),Z6832,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7526 u92 92),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4566 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z5540 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),Z6927,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3509,(R Z7691 u92 92),Z3509,Z3509⟩⟩,⟨⟨Z679,(R Z4986 u32 32),Z679,Z679⟩,⟨Z1564,(R Z5664 u100 100),Z1564,Z1564⟩,⟨(R u48 Z2459 48),Z7084,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4214,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z5322,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,Z6734,Z1829,Z1829⟩,⟨(R Z2848 u56 56),Z7372,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4422 u32 32) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5438 u32 32),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6851,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7564,Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4616 u60 60),Z519,Z519⟩,⟨Z1344,(R (R Z5589 u32 32) u100 100),Z1344,Z1344⟩,⟨Z2224,Z6953,Z2224,Z2224⟩,⟨Z3568,(R Z7736 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z5012,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),(R (R Z5685 u60 60) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2548 121),Z7173,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),Z5193,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R (R Z5750 u56 56) u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z7255 u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4275,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z987 20),(R Z5354 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1899,Z6787,Z1899,Z1899⟩,⟨Z2910,Z7455,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z368 71),(R Z4472 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5475 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6885,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3417,(R Z7594 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4926,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1461,(R Z5617 u32 32),Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u112 112),Z7010,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3633,(R Z7761 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5233 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5791,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u20 Z2670 20),Z7301,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z295,(R Z4324 u100 100),Z295,Z295⟩,⟨Z1050,(R Z5384 u114 114),Z1050,Z1050⟩,⟨(R (R Z1945 u46 46) u54 54),Z6811,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7507,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4516,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u84 84),(R (R Z5515 u32 32) u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2131,Z6901,Z2131,Z2131⟩,⟨Z3456,(R Z7633 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z647,Z4961,Z647,Z647⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5647 u32 32) u56 56),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2401,Z7060,Z2401,Z2401⟩,⟨Z3668,Z7823,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4074 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5274 u56 56),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z1816 u100 100),(R (R Z5866 u56 56) u60 60),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,Z7337,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),Z4383,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5415 u56 56) u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7533,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4578 u56 56),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,(R Z5557 u60 60),Z1288,Z1288⟩,⟨Z2194,Z6933,Z2194,Z2194⟩,⟨Z3521,(R Z7696 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u94 Z686 94),(R Z4991 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1579 u63 63),(R (R Z5669 u56 56) u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z7097 u92 92),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z971 20),(R Z5327 u32 32),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,⟨Z2852,Z7400,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),(R Z4432 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5443 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3359,Z7570,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z526 76),(R Z4674 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1358,(R (R Z5594 u32 32) u100 100),Z1358,Z1358⟩,⟨Z2233,Z6963,Z2233,Z2233⟩,⟨Z3574,(R Z7743 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R Z5018 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1635 94),(R (R (R Z5696 u60 60) u100 100) u114 114),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2576,Z7196,Z2576,Z2576⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5200,Z811,Z811⟩,⟨Z1723,(R Z5762 u114 114),Z1723,Z1723⟩,⟨Z2646,Z7266,Z2646,Z2646⟩⟩,⟨⟨Z267,(R Z4290 u114 114),Z267,Z267⟩,⟨(R u20 Z992 20),(R Z5359 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1905,(R Z6796 u92 92),Z1905,Z1905⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7491 u92 92),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4476 u100 100),Z387,Z387⟩,⟨Z1210,(R Z5482 u114 114),Z1210,Z1210⟩,⟨(R u57 Z2091 57),Z6889,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3425,Z7600,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4935 u60 60),Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5622 u32 32) u56 56),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7022,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3642,Z7774,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3967 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z866 20),(R Z5238 u32 32),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1765,(R (R Z5804 u56 56) u114 114),Z1765,Z1765⟩,⟨(R (R Z2713 u100 100) u114 114),Z7309,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z302 7),Z4334,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,(R Z5388 u60 60),Z1070,Z1070⟩,⟨Z1951,Z6816,Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z7516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z447,Z4540,Z447,Z447⟩,⟨(R u57 Z1244 57),(R Z5522 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6911,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3471,(R Z7647 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4974,Z652,Z652⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5654 u100 100),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R Z2427 u63 63),Z7068,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3675,Z7849,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z921 20),(R (R Z5301 u60 60) u114 114),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1821,Z6716,Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),Z7341,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 Z1107 94),(R Z5425 u114 114),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1993 7),(R Z6841 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z7547,Z3321,Z3321⟩⟩,⟨⟨Z486,(R Z4584 u60 60),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5574 u56 56) u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z6939,Z2207,Z2207⟩,⟨Z3527,Z7713,Z3527,Z3527⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4996 u100 100) u114 114),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u127 Z1586 127),(R Z5675 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2507,(R Z7129 u92 92),Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4242 u56 56),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z975 20),(R (R Z5340 u32 32) u100 100),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1837,Z6757,Z1837,Z1837⟩,⟨(R u127 Z2856 127),Z7409,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4436 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2032 48),Z6865,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3376,Z7581,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4687 u60 60) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1378,(R Z5599 u32 32),Z1378,Z1378⟩,⟨(R Z2240 u123 123),Z6974,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3593,(R Z7748 u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),Z5025,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R Z5702 u56 56) u100 100),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7206,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z833,(R Z5206 u60 60),Z833,Z833⟩,⟨Z1731,(R (R Z5776 u56 56) u114 114),Z1731,Z1731⟩,⟨Z2655,Z7280,Z2655,Z2655⟩⟩,⟨⟨Z272,Z4300,Z272,Z272⟩,⟨Z1025,(R Z5371 u60 60),Z1025,Z1025⟩,⟨Z1921,Z6801,Z1921,Z1921⟩,⟨(R (R Z2930 u118 118) u128 128),Z7495,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R (R Z5497 u60 60) u114 114),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7612,Z3441,Z3441⟩⟩,⟨⟨Z624,Z4947,Z624,Z624⟩,⟨(R u94 Z1476 94),(R Z5628 u32 32),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2334,Z7041,Z2334,Z2334⟩,⟨Z3649,Z7801,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z877 20),(R (R Z5244 u32 32) u56 56),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1777,(R (R Z5826 u60 60) u114 114),Z1777,Z1777⟩,⟨(R (R Z2717 u84 84) u100 100),Z7318,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4348 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,(R Z5403 u114 114),Z1075,Z1075⟩,⟨(R (R Z1971 u110 110) u118 118),Z6823,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R Z7522 u92 92),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4555,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5527 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z6922 u92 92),Z2171,Z2171⟩,⟨Z3500,Z7665,Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4981 u32 32),Z663,Z663⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5659 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u127 Z2443 127),Z7075,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,(R Z5315 u100 100),Z928,Z928⟩,⟨Z1825,(R Z6721 u92 92),Z1825,Z1825⟩,⟨Z2825,(R Z7357 u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4408,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R Z5433 u32 32),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z6845 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z7555,Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),Z4602,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,(R Z5582 u60 60),Z1322,Z1322⟩,⟨Z2216,Z6947,Z2216,Z2216⟩,⟨Z3545,Z7722,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z5002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z5681 u100 100) u114 114),Z1591,Z1591⟩,⟨(R u57 Z2522 57),(R Z7135 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩⟩,⟨⟨⟨Z194,Z4254,Z194,Z194⟩,⟨(R u20 Z979 20),(R Z5344 u32 32),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1843,Z6765,Z1843,Z1843⟩,⟨(R u127 Z2862 127),Z7418,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4450 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5462 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z6872,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3384,Z7586,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z581 76),(R Z4699 u56 56),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z5606 u32 32) u60 60),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2244,(R Z6982 u92 92),Z2244,Z2244⟩,⟨Z3606,(R Z7752 u92 92),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5712,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7217 u92 92),Z2619,Z2619⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5051 u56 56),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),(R Z5738 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7250 u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4267 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z984 20),(R (R Z5350 u32 32) u60 60),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1893,Z6780,Z1893,Z1893⟩,⟨(R u127 Z2868 127),(R Z7447 u92 92),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4462 u32 32) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5470 u56 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),Z6879,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3412,(R Z7591 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4724 u56 56) u60 60),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u20 Z1396 20),(R Z5613 u32 32),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2272 76),(R Z6996 u92 92),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3613,(R Z7758 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5220 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5784 u60 60),Z1756,Z1756⟩,⟨(R Z2665 u123 123),(R Z7297 u92 92),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z292,Z4316,Z292,Z292⟩,⟨Z1046,(R Z5379 u56 56),Z1046,Z1046⟩,⟨Z1928,(R Z6808 u92 92),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7504,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4502 u56 56) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),(R Z5511 u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3449,Z7621,Z3449,Z3449⟩⟩,⟨⟨Z641,Z4956,Z641,Z641⟩,⟨Z1485,(R (R (R Z5641 u32 32) u60 60) u114 114),Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),Z7054,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3661,Z7813,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5255 u56 56) u100 100),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1813 u100 100),(R (R Z5858 u60 60) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7329,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4364 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5410 u60 60),Z1088,Z1088⟩,⟨Z1977,Z6833,Z1977,Z1977⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7528 u92 92),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4568 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),(R Z5548 u56 56),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6929,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3512,(R Z7692 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z680,(R Z4987 u32 32),Z680,Z680⟩,⟨(R Z1574 u32 32),(R (R Z5666 u100 100) u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u48 Z2461 48),(R Z7085 u92 92),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),Z5323,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1830,Z6737,Z1830,Z1830⟩,⟨(R (R Z2849 u56 56) u63 63),Z7375,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4424 u32 32) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5439 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6856,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z522 76),(R Z4627 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1346,(R (R Z5590 u32 32) u100 100),Z1346,Z1346⟩,⟨Z2226,Z6954,Z2226,Z2226⟩,⟨Z3569,(R Z7739 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1598 127),(R (R Z5693 u100 100) u114 114),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2550 121),Z7176,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),(R Z5195 u32 32),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,Z5756,Z1712,Z1712⟩,⟨Z2642,Z7259,Z2642,Z2642⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨(R u20 Z988 20),(R Z5355 u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1900,Z6793,Z1900,Z1900⟩,⟨Z2911,Z7474,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z369 71),(R Z4473 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z5476,Z1182,Z1182⟩,⟨Z2083,Z6886,Z2083,Z2083⟩,⟨Z3420,(R Z7595 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4927,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1464,(R (R Z5619 u32 32) u114 114),Z1464,Z1464⟩,⟨Z2295,Z7011,Z2295,Z2295⟩,⟨Z3635,(R Z7762 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5235 u32 32) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5793 u56 56),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u20 Z2676 20),Z7302,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z296,Z4330,Z296,Z296⟩,⟨Z1053,Z5385,Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z6812,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7510,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1235,(R Z5516 u32 32),Z1235,Z1235⟩,⟨Z2136,Z6902,Z2136,Z2136⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩,⟨⟨Z649,(R Z4963 u56 56),Z649,Z649⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5648 u32 32) u60 60),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u48 Z2402 48),Z7061,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3670,Z7825,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5275 u60 60),Z917,Z917⟩,⟨Z1817,(R (R Z5869 u56 56) u60 60),Z1817,Z1817⟩,⟨Z2761,Z7338,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z320 71),Z4384,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R Z5419 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z7539,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z480 76),(R Z4580 u56 56),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1302,(R Z5560 u114 114),Z1302,Z1302⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,⟨Z3522,Z7699,Z3522,Z3522⟩⟩,⟨⟨Z689,(R Z4992 u100 100),Z689,Z689⟩,⟨Z1580,(R (R Z5670 u60 60) u100 100),Z1580,Z1580⟩,⟨(R u48 Z2472 48),Z7101,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z972 20),(R Z5328 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,⟨(R u127 Z2853 127),(R Z7401 u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4433 u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5444 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6861,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z529 76),(R Z4675 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1363,(R (R (R Z5595 u32 32) u56 56) u100 100),Z1363,Z1363⟩,⟨(R Z2236 u123 123),Z6965,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3575,(R Z7744 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),Z5021,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5698 u100 100),Z1640,Z1640⟩,⟨(R (R Z2581 u54 54) u58 58),Z7197,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5203,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5765 u56 56),Z1724,Z1724⟩,⟨Z2649,Z7267,Z2649,Z2649⟩⟩,⟨⟨Z268,(R Z4291 u114 114),Z268,Z268⟩,⟨(R u20 Z994 20),(R (R Z5360 u56 56) u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1914,Z6798,Z1914,Z1914⟩,⟨(R (R Z2926 u118 118) u128 128),Z7492,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4478 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z5486 u60 60),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z6890,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,Z7605,Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4939 u32 32),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5623 u32 32) u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7037,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3644,Z7782,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z868 20),(R (R Z5241 u32 32) u114 114),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1767,(R (R Z5805 u60 60) u114 114),Z1767,Z1767⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7310 u92 92),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4336,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R Z5391 u114 114),Z1072,Z1072⟩,⟨Z1954,Z6817,Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7517,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z457,(R Z4544 u56 56),Z457,Z457⟩,⟨(R u57 Z1248 57),(R Z5523 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6918,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3472,(R Z7648 u92 92),Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4977 u60 60),Z653,Z653⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5655 u100 100),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u127 Z2439 127),Z7069,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4116 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z922 20),(R Z5305 u60 60),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1822,Z6717,Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),Z7342,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4400 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R Z5428 u56 56),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z6842 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,Z7550,Z3322,Z3322⟩⟩,⟨⟨Z491,Z4591,Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5575 u60 60) u114 114),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2209,Z6940,Z2209,Z2209⟩,⟨Z3530,Z7718,Z3530,Z3530⟩⟩,⟨⟨(R Z700 u110 110),(R Z4997 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1588 127),(R Z5676 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2509 57),(R Z7130 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4244 u56 56),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z976 20),(R Z5341 u32 32),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,Z6758,Z1838,Z1838⟩,⟨Z2858,Z7412,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),(R Z4440 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5449 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2035 48),Z6867,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3378,Z7582,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4688 u60 60) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1379,(R (R Z5602 u32 32) u114 114),Z1379,Z1379⟩,⟨(R Z2241 u123 123),Z6976,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3594,(R Z7749 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R Z5026 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5703 u60 60) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7207,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5209 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R (R Z5777 u60 60) u114 114),Z1734,Z1734⟩,⟨Z2658,Z7284,Z2658,Z2658⟩⟩,⟨⟨Z286,(R Z4303 u56 56),Z286,Z286⟩,⟨Z1027,Z5373,Z1027,Z1027⟩,⟨Z1922,Z6804,Z1922,Z1922⟩,⟨(R u57 Z2939 57),Z7496,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4490 u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5501 u60 60),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7613,Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4950 u60 60),Z625,Z625⟩,⟨(R u94 Z1478 94),(R (R Z5630 u32 32) u60 60),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2336,Z7042,Z2336,Z2336⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z879 20),(R (R Z5245 u32 32) u60 60),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1787,Z5828,Z1787,Z1787⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7320,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z310 7),Z4356,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R Z5404 u114 114),Z1076,Z1076⟩,⟨(R Z1973 u118 118),Z6824,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R Z7523 u92 92),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4556,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5528 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z6924,Z2177,Z2177⟩,⟨Z3501,Z7673,Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4982 u32 32),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5660 u56 56) u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u127 Z2444 127),Z7076,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4206 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z5317,Z943,Z943⟩,⟨Z1826,Z6725,Z1826,Z1826⟩,⟨Z2837,(R Z7359 u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z329 71),(R Z4412 u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1116 94),(R Z5434 u32 32),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),(R Z6846 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3327,Z7556,Z3327,Z3327⟩⟩,⟨⟨(R Z515 u12 12),(R Z4610 u56 56),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u94 Z1331 94),(R (R Z5584 u56 56) u60 60),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2217,(R Z6949 u92 92),Z2217,Z2217⟩,⟨Z3563,Z7732,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),Z5003,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),(R Z5682 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2525 57),(R Z7136 u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4260,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z5346 u32 32) u114 114),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1844,(R Z6769 u92 92),Z1844,Z1844⟩,⟨Z2863,Z7428,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),(R Z4451 u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5464,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z6873,Z2059,Z2059⟩,⟨Z3385,Z7587,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z583 76),(R Z4704 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5608 u32 32),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u48 Z2247 48),Z6990,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3608,(R Z7753 u92 92),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5044 u56 56) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5715 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7221,Z2623,Z2623⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35592 ok35592)
