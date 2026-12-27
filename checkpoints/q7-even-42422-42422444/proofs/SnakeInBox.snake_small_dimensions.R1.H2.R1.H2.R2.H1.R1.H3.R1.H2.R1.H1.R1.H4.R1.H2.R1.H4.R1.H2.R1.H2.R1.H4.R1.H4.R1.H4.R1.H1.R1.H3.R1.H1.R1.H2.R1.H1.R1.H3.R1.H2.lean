import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 94566456492076) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 7969660049559096819724) (lf 125908377215173) (lf 125908377215173)) (lf 62129454227529)) (node (node (lf 900799099506311300) (lf 136351522422836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578930204810) (lf 9150548940839411433544) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906480331) (lf 7305649324896429572116) (lf 15906480331) (lf 15906480331)) (lf 1666396739890462770)) (node (node (lf 12013707411) (lf 1116978477548240924) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1053967665586847844) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 792721502327144480) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 1279039888305635348) (lf 1026920777309929512) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 7305631303900850290696) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 828759095439196208) (lf 14967038111) (lf 14967038111)) (lf 3408183))) (node (node (node (lf 1597573) (lf 102261024309259) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9150503893848021368884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545428901930)) (node (node (lf 81000833945388945089052676) (lf 13422559304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 1117002667207360584) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 7010591491709087449108) (lf 7449862223) (lf 7449862223)) (lf 8523800631)) (node (node (lf 117108525670547) (lf 7896026204447548293148) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 1103478675661520916) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 7969849213937586257956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227925)) (node (node (lf 8117414157133615939724) (lf 963886874261880872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309471) (lf 7969741112153366380552) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 1071957873766760504) (lf 15504007363) (lf 15504007363)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 9150620987438333214772) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 7305703363693911605260) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061)) (node (node (lf 647199) (lf 14362083414) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1117004866230616140) (lf 7449468967) (lf 7449468967)) (node (lf 1761491) (lf 7969741119849947774998) (lf 1761491) (lf 1761491)) (lf 136905708437720)) (node (node (lf 10256777031044682629126) (lf 8855401011470265925660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 5682227753418909384712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 7231952430489609371686) (lf 136903762043093) (lf 136903762043093)) (lf 3178785)) (node (node (lf 12819112095) (lf 1117019159478976552) (lf 12819112095) (lf 12819112095)) (node (lf 103366442483872) (lf 7231952413996934955016) (lf 103366442483872) (lf 103366442483872)) (lf 1099008066820260004) (lf 3178841))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 100064014630966) (lf 57727649128457) (lf 57727649128457)) (node (lf 972888033719779464) (lf 7231817312605183361044) (lf 972888033719779464) (lf 972888033719779464)) (lf 131957436268774)) (node (node (lf 9731940489) (lf 15301853284) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1117010363385905238) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 7231844337501482516506) (lf 121510599237781) (lf 121510599237781)) (lf 1040505)) (node (node (lf 87421711769747) (lf 954857684640038952) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 7010429355525432049672) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 7969903258232626429990) (lf 122060556353738) (lf 122060556353738)) (lf 3260715)) (node (node (lf 1335331) (lf 9150404810258172526636) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 8191327221019652587528) (lf 46734412128323) (lf 46734412128323)) (lf 135805189808295) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 1105960) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1053936879261270060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 6124994649384040972300) (lf 117111747289221) (lf 117111747289221)) (lf 57731139051561)) (node (node (lf 109960827576452) (lf 117659958689846) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131685) (lf 1080973869248675912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 6494001592850987663380) (lf 14832738501) (lf 14832738501)) (lf 2007219)) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1117021358905032810) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 6789149506826970382372) (lf 135804250415303) (lf 135804250415303)) (lf 3195149)) (node (node (lf 86322065875085) (lf 102261024309288) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548445) (lf 6493992579054663139336) (lf 1548445) (lf 1548445)) (node (lf 6510338081) (lf 7969903263730184568880) (lf 6510338081) (lf 6510338081)) (lf 3162431))) (node (node (node (lf 1597575) (lf 136347495694347) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 954862085505450036) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 7969732107153134878732) (lf 127008023060679) (lf 127008023060679)) (lf 130307900137643)) (node (node (lf 112711552868493) (lf 126457528238156) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 963882478899740748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174882961) (lf 7305766418486741418004) (lf 16174882961) (lf 16174882961)) (lf 16712130791)) (node (node (lf 117110136348821) (lf 837755301054070812) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 1103512760522489876) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 7969885242734605287460) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 2214846491) (lf 117654187327528) (lf 2214846491) (lf 2214846491)) (node (lf 12819341473) (lf 6494019600652427411464) (lf 12819341473) (lf 12819341473)) (node (lf 8634112179769926238370) (lf 972881980096708670) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 12214255656) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1080962875072053300) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 7305766414088694906892) (lf 57729259970569) (lf 57729259970569)) (lf 15906676941)) (node (node (lf 1187975) (lf 131955757547606) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1026937269984690260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 7969822184643240591382) (lf 1728659) (lf 1728659)) (lf 136905573990584)) (node (node (lf 100615985488019) (lf 1053928081825988636) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 6272523563778688778248) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311374647496) (lf 8191183122324250886182) (lf 119311374647496) (lf 119311374647496)) (lf 3195173)) (node (node (lf 14966579355) (lf 136347898544168) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8781478916191355863048) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3211615))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 1116992771602710582) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175328513094792527882) (lf 6125039689778361270292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040935654)) (node (node (lf 10805715081) (lf 136355146301546) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 1053967664244621408) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 6789149501329412243482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991329)) (node (node (lf 10537361555) (lf 94566456066088) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 5903633718300100444168) (lf 103916399648923) (lf 103916399648923)) (node (lf 122059885199514) (lf 999890383721447462) (lf 122059885199514) (lf 122059885199514)) (lf 3178801)) (node (node (lf 11208532131) (lf 837764097147093036) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 5534689831825006821388) (lf 55531042086981) (lf 55531042086981)) (lf 1108012517094375590) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 786443) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 7896026217641687826484) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7010456379322219577356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500509225)) (node (node (lf 614411) (lf 128655075131446) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 8855464086054305038408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480269) (lf 8191102047635353419796) (lf 15906480269) (lf 15906480269)) (lf 1859795)) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1103469878763061256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 7305676355290286866468) (lf 118211661586583) (lf 118211661586583)) (lf 3162383)) (node (node (lf 103914654638229) (lf 1026930672914726952) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 738665112659066888) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8191210153817619808312) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1053941275965521972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 7010510422517748121612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 129207851638955)) (node (node (lf 7526974222789667537028) (lf 117661971955796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1117004865827766348) (lf 3288719403) (lf 3288719403)) (node (lf 16107798672) (lf 972858890352525332) (lf 16107798672) (lf 16107798672)) (lf 16577781943)) (node (node (lf 954862087519248530) (lf 918820092333621276) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 100617327796375) (lf 1103483074916057126) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 765703203097755686) (lf 66526963769431) (lf 66526963769431)) (lf 3162395)) (node (node (lf 2080595991) (lf 125351037239336) (lf 2080595991) (lf 2080595991)) (node (lf 12685090993) (lf 8781415865796572561416) (lf 12685090993) (lf 12685090993)) (node (lf 1603338648727339076) (lf 972886378143219782) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 14227767336) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 918834385984782390) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 891789699013197836) (lf 110514274869385) (lf 110514274869385)) (lf 1957999)) (node (node (lf 86871083401350) (lf 15435874400) (lf 86871083401350) (lf 86871083401350)) (node (lf 16174686381) (lf 8634112170965712289876) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522516036) (lf 7969849206241004863510) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1941725)) (node (node (lf 963857191810515078) (lf 8855464061865049227292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405154423445291048) (lf 7305541231908302716936) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14967087307) (lf 8191210143922015158310) (lf 14967087307) (lf 14967087307)) (lf 3260711)) (node (node (lf 8191210140627843104918) (lf 7896017206044386557996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 40134925950981) (lf 11543756844) (lf 40134925950981) (lf 40134925950981)) (node (lf 90067113590792198824411146) (lf 8855401027962940342330) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053954476615417994) (lf 7305631310497920057364) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16175194289)) (node (node (lf 1319057) (lf 16644030584) (lf 1319057) (lf 1319057)) (node (lf 12550824083) (lf 126452293746784) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6125057710773940551712) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 12550660251) (lf 1026919677798285352) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 6789077433839769534472) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7969786166841337839658) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 11476983971) (lf 954857685445673004) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 6124985642184786214924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 57731273498697) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 1032203) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 7896044232040197341236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167501956) (lf 6125039685380314759180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227)) (node (node (lf 1663115) (lf 12483035194) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1035937873914544200) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 765693307493105684) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 10182836931262867980292) (lf 9150395794262824747036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638441930775) (lf 1103486371706159116) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 7305703376888051138596) (lf 135804116066455) (lf 135804116066455)) (lf 3293455)) (node (node (lf 103914386137229) (lf 109959619084328) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732696719070564040734) (lf 7010510420318724866056) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 891813888269008952) (lf 15772459235) (lf 15772459235)) (lf 3342661))) (node (node (node (lf 1089541) (lf 10469769244) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 8486529193584326639668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 7305676342096147333132) (lf 48933166964805) (lf 48933166964805)) (lf 1062978719843958954)) (node (node (lf 253969) (lf 128657088397396) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1026932873683042380) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 6493992586751244533782) (lf 14430150867) (lf 14430150867)) (lf 8121032793)) (node (node (lf 1237015) (lf 8855392004271011168284) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 134705073422430) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 7969786164642314584102) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 6375596055) (lf 1035953265466703912) (lf 6375596055) (lf 6375596055)) (node (lf 104466222612656) (lf 7969786148149640167432) (lf 104466222612656) (lf 104466222612656)) (node (lf 1603338648727093284) (lf 1071975465952804952) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473749))) (node (node (node (lf 11074183301) (lf 16107044904) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 954863183003811894) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564270277) (lf 6125012668180596998164) (lf 14564270277) (lf 14564270277)) (lf 69826438324327)) (node (node (lf 3288473613) (lf 1032288) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1053958869493825620) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 999881587628425238) (lf 119311307530437) (lf 119311307530437)) (lf 8523735135)) (node (node (lf 1269787) (lf 1116978477951549468) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 6051198663690790535176) (lf 16711622839) (lf 16711622839)) (node (lf 14967005387) (lf 882796793409601574) (lf 14967005387) (lf 14967005387)) (lf 3457321)) (node (node (lf 1297089471455674384) (lf 7822239236948668891180) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161633475) (lf 891787499989942280) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 3506533))) (node (node (node (lf 79791760605864921497911300) (lf 12080382004) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 8412670170690432434248) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098199564) (lf 6493992585651732906004) (lf 182524098199564) (lf 182524098199564)) (lf 974899)) (node (node (lf 1812111379) (lf 954848888546983964) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869908) (lf 136347898544224) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232641372183) (lf 6789149504627947126816) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 18143888236565) (lf 98964502642728) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 6051252706886319079432) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001999) (lf 855777394668585002) (lf 53332690001999) (lf 53332690001999)) (lf 3473717)) (node (node (lf 15235113123) (lf 1026915279752134700) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 7010429357724455305228) (lf 125907840311491) (lf 125907840311491)) (lf 66527500755017) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 8191020978444014092300) (lf 117111478853765) (lf 117111478853765)) (lf 62129454227497)) (node (node (lf 900799099506311300) (lf 12080627764) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 963880279876485192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980237) (lf 7969732111551181389844) (lf 13758980237) (lf 13758980237)) (lf 2023669)) (node (node (lf 14161191059) (lf 85770363011100) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 9150666049822886068324) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 891800694129475616) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 1279038238836817932) (lf 1116992771199516712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 720650714149552136) (lf 12685107357) (lf 12685107357)) (node (lf 14967029918) (lf 855780693203468336) (lf 14967029918) (lf 14967029918)) (lf 3277113))) (node (node (node (lf 1138823) (lf 954873077803057159) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049348) (lf 918833288486420532) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821732469624815622) (lf 7969714092754625363980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1630361895557480490)) (node (node (lf 81000834017446539126980612) (lf 136352864600136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 954875277631717452) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915785) (lf 8191183112428646236180) (lf 16174915785) (lf 16174915785)) (lf 7986798679)) (node (node (lf 117110136283283) (lf 819740900531290140) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 1103486372243030036) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 855774096133701668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326229)) (node (node (lf 8117414155484147122316) (lf 116554675683368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015844192414) (lf 8191102041038283653128) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007331) (lf 7305793463174249873470) (lf 15504007331) (lf 15504007331)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 10470015004) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1035926878798266420) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 7969786150348663422988) (lf 57729259986953) (lf 57729259986953)) (lf 16175177957)) (node (node (lf 647215) (lf 125358687682646) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 963886874932985940) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 8191102048734865047574) (lf 14430134467) (lf 14430134467)) (lf 136905708437688)) (node (node (lf 10256777044238822162438) (lf 9150548916650155622428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 5903588682303826657288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 7305739406784581795878) (lf 136903762043081) (lf 136903762043081)) (lf 3211553)) (node (node (lf 14966595743) (lf 126452293746728) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 7305739390291907379208) (lf 1597507) (lf 1597507)) (lf 1099004218327990436) (lf 3277145))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 57728185999369) (lf 8855464076158700388406) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 131957436268774)) (node (node (lf 10805715085) (lf 128658296356966) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 117656200675414) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 7305631313796454940698) (lf 119311307415701) (lf 119311307415701)) (lf 1040497)) (node (node (lf 102815008792731) (lf 94564442800168) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 7969660047360073564168) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060556353690) (lf 909818391173873702) (lf 122060556353690) (lf 122060556353690)) (lf 3309867)) (node (node (lf 2617548835) (lf 819749698637578284) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 972852293282758664) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365720846534) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 1138728) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 1116987274044571692) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 675616916899020812) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642313)) (node (node (lf 106507) (lf 12214599734) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1117002666804510792) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480325) (lf 6789149498030877360148) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 12013756563) (lf 8486276978811053899804) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1117024657439916144) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 7305658340891777351716) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 103914386186389) (lf 918844280247222312) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 6789140484234552836104) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 972874283515314224) (lf 6510288929) (lf 6510288929)) (lf 3244351))) (node (node (node (lf 1204363) (lf 131950456062064) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 8486466143189543338036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 738667311682322444) (lf 127008023044291) (lf 127008023044291)) (lf 131407411962059)) (node (node (lf 112711552835717) (lf 131955086458956) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1026932871938179148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107798728) (lf 855765300040679444) (lf 16107798728) (lf 16107798728)) (lf 16712130775)) (node (node (lf 117110136283269) (lf 8633977032190565351452) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 1103478676466827296) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 891802893152731172) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 2214846487) (lf 1026938369496236072) (lf 2214846487) (lf 2214846487)) (node (lf 12819308721) (lf 6789167505832317108232) (lf 12819308721) (lf 12819308721)) (node (lf 1876069) (lf 7969885260326791331908) (lf 1876069) (lf 1876069)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 12482723880) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 1116991672091082804) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 855760901994168332) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909)) (node (node (lf 1302673) (lf 136353804124246) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 1080980466318442580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 8191183113528157863958) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 118209782145171) (lf 1116978477548699676) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 6493884492663606050824) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117012018962530504) (lf 828753597881057318) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162407)) (node (node (lf 12819095703) (lf 6715425585324827770924) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7231979435594699227144) (lf 13356277955) (lf 13356277955)) (lf 61029942616135) (lf 3277151))) (node (node (node (lf 1368199) (lf 128654404042796) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 7896125300132025040954) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 6789122476433113088020) (lf 13758980291) (lf 13758980291)) (lf 1974385)) (node (node (lf 11879456905) (lf 15704506474) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1117018059967332448) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 7969741122048971030554) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 925793)) (node (node (lf 12550643867) (lf 819754091852234792) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 6051207670890045292552) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810645) (lf 8781650069469870669862) (lf 1810645) (lf 1810645)) (lf 3211569)) (node (node (lf 11476967587) (lf 918828888426643500) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 5682263784414951669772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108016365720617126) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 1138784) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 8412535051706494795828) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 7231817308207136849932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807751488355205487820872)) (node (node (lf 1155211) (lf 131953610063926) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 9150611991234194735176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 747678908983590932) (lf 121509793800333) (lf 121509793800333)) (lf 1859763)) (node (node (lf 46732801122323) (lf 810733701276532764) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 134699302060040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 7969759141945038684196) (lf 135804653068487) (lf 135804653068487)) (lf 3211535)) (node (node (lf 121506840682645) (lf 1035937872303685672) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638576148527) (lf 6272640657369000624136) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 855785091249979448) (lf 6778806339) (lf 6778806339)) (lf 3178821))) (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1080962874132398132) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575462789254) (lf 7305658327697637818380) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1071986469458690250)) (node (node (lf 7527046280383705464964) (lf 14227865684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 112158642536524) (lf 3288719399) (lf 3288719399)) (node (lf 16107765904) (lf 999880488116797460) (lf 16107765904) (lf 16107765904)) (lf 16577650871)) (node (node (lf 954862087049461892) (lf 918820094346887196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 134701986414640) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 6789194543922755797030) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 4228112411) (lf 126450683084840) (lf 4228112411) (lf 4228112411)) (node (lf 12685090977) (lf 6789194527430081380360) (lf 12685090977) (lf 12685090977)) (node (lf 1603338648727339044) (lf 999907975907491910) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 14362001448) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 8855355989767643299894) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270279) (lf 972854492306014220) (lf 14564270279) (lf 14564270279)) (lf 62129856929895)) (node (node (lf 1187857) (lf 15704342624) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8855473099850629562452) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522515988) (lf 8191210135125922136086) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1941693)) (node (node (lf 963870385950048390) (lf 1026906485403975708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1405189058262908968) (lf 630578721601978376) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 14967087259) (lf 855775195645329446) (lf 14967087259) (lf 14967087259)) (lf 3309863)) (node (node (lf 1318945) (lf 810742497369554988) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 7969876220142187741192) (lf 13624729795) (lf 13624729795)) (lf 108203214782563847118798886) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 100067638165556) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 918844281589432392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7969714097152671875092) (lf 1679437) (lf 1679437)) (lf 16175177905)) (node (node (lf 1450129) (lf 774704900767809564) (lf 1450129) (lf 1450129)) (node (lf 6863008549520194945170) (lf 1117021358502264928) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 7969732118148251156512) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 12550627475) (lf 1035926877187244072) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 7305586267904576503816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832803997) (lf 792726999885283370) (lf 14832803997) (lf 14832803997)) (lf 3375413)) (node (node (lf 12013854883) (lf 8412670155297269645356) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 6272559594774731063308) (lf 117111478853827) (lf 117111478853827)) (lf 57731273498665) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 1138814) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049378) (lf 918833286473154612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 6789122472035066576908) (lf 1630279) (lf 1630279)) (lf 61030076604459)) (node (node (lf 1155085) (lf 12483280954) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1053952272424058952) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 7010555462912068419604) (lf 7449731147) (lf 7449731147)) (lf 2007269)) (node (node (lf 10182981046450943836164) (lf 810733703289798684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 1103503963892465676) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 7969786163542802956324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326223)) (node (node (lf 121506572181645) (lf 954875276826345512) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325111) (lf 7231871349203642138632) (lf 12819325111) (lf 12819325111)) (node (lf 15369789635) (lf 8781541992974418231352) (lf 15369789635) (lf 15369789635)) (lf 3162439))) (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 8855464075059188760628) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259987013) (lf 7969759128750899150860) (lf 57729259987013) (lf 57729259987013)) (lf 16175177963)) (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8855473095452583051340) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 7969732112650693017622) (lf 1745107) (lf 1745107)) (lf 8121032761)) (node (node (lf 47832446984211) (lf 9150539909450900865052) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 134706147213416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 8191147093527231856678) (lf 66526963769417) (lf 66526963769417)) (lf 3326235)) (node (node (lf 6375858207) (lf 1080989262411497512) (lf 6375858207) (lf 6375858207)) (node (lf 104466222612640) (lf 8191147077034557440008) (lf 104466222612640) (lf 104466222612640)) (node (lf 125909316706469) (lf 1071978764487688286) (lf 125909316706469) (lf 125909316706469)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 16643981352) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1026920777310273590) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 6493947549655459119124) (lf 13490495625) (lf 13490495625)) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1080980467258097748) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 6125039693076896153626) (lf 121510330785989) (lf 121510330785989)) (lf 8523735103)) (node (node (lf 85231410240267290920763402) (lf 819749693805658152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 6124985639985762959368) (lf 16711622837) (lf 16711622837)) (node (lf 14967005339) (lf 7969885243834116915238) (lf 14967005339) (lf 14967005339)) (lf 3162411)) (node (node (lf 10805829789) (lf 819749696624312364) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 8781541966586139164680) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 3539301))) (node (node (node (lf 9740205152082650513412) (lf 125356405981236) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129205167022243) (lf 9150539933640156676168) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 6789140490831622602772) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 811091)) (node (node (lf 1812127763) (lf 963856087935942684) (lf 1812127763) (lf 1812127763)) (node (lf 11363446580124630417428) (lf 8855473108646722584676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215151174) (lf 7305658338692754096160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 18143888236557) (lf 900819985864507432) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 6125039683181291503624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 7969903260431649685546) (lf 69825498701911) (lf 69825498701911)) (lf 3506485)) (node (node (lf 8338730055520019054755) (lf 1035922479141093420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 7231790286609372577804) (lf 125908377182403) (lf 125908377182403)) (lf 66527500754985) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 9060483083) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 1026915281496997932) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571875973) (lf 666609717644263436) (lf 125907571875973) (lf 125907571875973)) (lf 66527500738633)) (node (node (lf 109960357789828) (lf 112162400469046) (lf 109960357789828) (lf 109960357789828)) (node (lf 1053944578863022218) (lf 1026930672914923592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 8191093040436098662420) (lf 121509793849541) (lf 121509793849541)) (lf 2007267)) (node (node (lf 10403111059) (lf 6641602571436743295004) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1117018060370149476) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 972865487422292000) (lf 135804653084887) (lf 135804653084887)) (lf 3326217)) (node (node (lf 88521223397525) (lf 100064014286888) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548469) (lf 6125057697579801018376) (lf 1548469) (lf 1548469)) (node (lf 6510338137) (lf 882802290967740464) (lf 6510338137) (lf 6510338137)) (lf 3359035))) (node (node (node (lf 1204359) (lf 125351037239307) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 954862083492184116) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 6125057699778824273932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13355938164155175485482)) (node (node (lf 95118293082253) (lf 13422805064) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 954875279644983372) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758963857) (lf 8781478922788425629716) (lf 13758963857) (lf 13758963857)) (lf 7986798647)) (node (node (lf 99516339626117) (lf 7896044218846057807900) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 1103489670777962516) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7969876235535350530084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 1026937269984591912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819341497) (lf 747672311913824264) (lf 12819341497) (lf 12819341497)) (node (lf 15772442819) (lf 882809987549134910) (lf 15772442819) (lf 15772442819)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 11543085096) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1053941277307781172) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 792710507210866700) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933)) (node (node (lf 81605370723245044590002182) (lf 126458199326806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8855401042256591503444) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 747680008495218710) (lf 14430134419) (lf 14430134419)) (lf 1121531563521802424)) (node (node (lf 10256777044239291965446) (lf 963856090620674076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 6051162634893771505672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 7453313359374526644262) (lf 136903762026697) (lf 136903762026697)) (lf 3244321)) (node (node (lf 10671579287) (lf 1117024657037197352) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7453313342881852227592) (lf 4765294659) (lf 4765294659)) (lf 9003074083391570215076) (lf 3342681))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 1026920779055136822) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175202411205714526218) (lf 7969687075554907602964) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16108085482)) (node (node (lf 11879456909) (lf 131956831289446) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1026938371241181270) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 7969714100451206758426) (lf 121510330671253) (lf 121510330671253)) (lf 1040481)) (node (node (lf 10671595675) (lf 1035922479140667432) (lf 10671595675) (lf 10671595675)) (node (lf 1414164371814629402) (lf 8191020976244990836744) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060556288154) (lf 8191327237512327004198) (lf 122060556288154) (lf 122060556288154)) (lf 3440941)) (node (node (lf 2885984291) (lf 7822257251347178405932) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 999873891047030792) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720846502) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 14227767303) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 6863008549512073887796) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 6125012663782550487052) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642281)) (node (node (lf 221195) (lf 125356540198966) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 109959619280968) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931085) (lf 7305658332095684329492) (lf 13758931085) (lf 13758931085)) (lf 2023635)) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1103458883646619656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 7969741127546529169444) (lf 122609976631495) (lf 122609976631495)) (lf 3260685)) (node (node (lf 103914386186381) (lf 954873077803057192) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 7305649318299359805448) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 999895881279586352) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 1335435) (lf 94568469331996) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 963869284760207412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 6494001588452941152268) (lf 963880284776317062) (lf 963880284776317062)) (lf 131407411962027)) (node (node (lf 112711552966797) (lf 136353133035596) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1035940071327137868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13691846800) (lf 8191237155624174780436) (lf 13691846800) (lf 13691846800)) (lf 16712130743)) (node (node (lf 810733704834072708) (lf 8855337961075482624028) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841255) (lf 1103489671583268896) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 972867686445547556) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 4228128799) (lf 1117010363385823272) (lf 4228128799) (lf 4228128799)) (node (lf 12819308705) (lf 7010528434717234380808) (lf 12819308705) (lf 12819308705)) (node (lf 57731139264581) (lf 891820485338775620) (lf 57731139264581) (lf 57731139264581)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 13422362664) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 7822257256844736544822) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 8191237151226128269324) (lf 13490512069) (lf 13490512069)) (lf 15906480301)) (node (node (lf 1302667) (lf 14362329174) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795094032) (lf 1117009263874277460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 828744801788035094) (lf 46734814781461) (lf 46734814781461)) (lf 2007261)) (node (node (lf 118209782210711) (lf 85770363469852) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136297) (lf 6789032397843495747592) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221000) (lf 8781478932684030279718) (lf 136354006221000) (lf 136354006221000)) (lf 3211559)) (node (node (lf 14966579351) (lf 6862999537914772619308) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7305766411889671651336) (lf 13624713411) (lf 13624713411)) (lf 61029942616103) (lf 3318163))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 918836587021303866) (lf 32438613270563) (lf 32438613270563)) (node (lf 15772262603) (lf 7010483405318030360596) (lf 15772262603) (lf 15772262603)) (lf 62129856913457)) (node (node (lf 1187977) (lf 136355548954736) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 125352782102624) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 7969786158045244817434) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 102815008776339) (lf 900818886352863272) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 6124994647185017716744) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 1071947978162110502) (lf 1810637) (lf 1810637)) (lf 3244337)) (node (node (lf 12013838499) (lf 918828890439909420) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243941) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 1032199) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 8486322028001467220020) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 7305604284502109274124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807751456828358694338600)) (node (node (lf 1269899) (lf 12214845494) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 1026930674659786824) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854107422429315212) (lf 6494019607249497178132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691)) (node (node (lf 46732801187861) (lf 8412526031313100505116) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1103463281961631756) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 765702103586127908) (lf 122609976533143) (lf 122609976533143)) (lf 3244303)) (node (node (lf 103914654638221) (lf 1080973869248479272) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705591) (lf 6494001586253917896712) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 8781505964177399201848) (lf 7181492323) (lf 7181492323)) (lf 3195205))) (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (node (lf 100066766635142) (lf 1116991671688233012) (lf 100066766635142) (lf 100066766635142)) (node (lf 1035945575395639430) (lf 747674510937079820) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1071986469458690218)) (node (node (lf 7527046286980976582794) (lf 125358553464916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 8855464088253328293964) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 720658410730946582) (lf 1728595) (lf 1728595)) (lf 1117028512710705334)) (node (node (lf 7822230220957683957892) (lf 7896161312436369653788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 134702925938750) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 7010555472807673069606) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 6375596059) (lf 136347495694376) (lf 6375596059) (lf 6375596059)) (node (lf 12685025441) (lf 7010555456314998652936) (lf 12685025441) (lf 12685025441)) (node (lf 13134550210374361710628) (lf 8781650087062056714310) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 786472) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 9150503894947532996662) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512009) (lf 6051207677487115059220) (lf 13490512009) (lf 13490512009)) (lf 69826572574827)) (node (node (lf 1140957193) (lf 16107044960) (lf 1140957193) (lf 1140957193)) (node (lf 131953275011216) (lf 1035944470984310868) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531270608053633044) (lf 855766399552307222) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1810621)) (node (node (lf 963870386419851398) (lf 9150638988642703196188) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416639157) (lf 5682263782215928414216) (lf 12416639157) (lf 12416639157)) (node (lf 14832787659) (lf 7305793449980110340134) (lf 14832787659) (lf 14832787659)) (lf 3326247)) (node (node (lf 1297054836638056464) (lf 9150395803058917769260) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161600707) (lf 882780300735184904) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 3424613))) (node (node (node (lf 9740061023700435124228) (lf 109963242962996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 918844283602698312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 6125057704176870785044) (lf 42336231399437) (lf 42336231399437)) (lf 132507124990128)) (node (node (lf 1204243) (lf 810733698323644444) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1117024657037197408) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 738678306798600224) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 6862900449933387776138) (lf 1080962874132037672) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 7969669054559328321544) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832738461) (lf 828755796904312874) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 15235080355) (lf 954857687458938924) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 6493920523659648335884) (lf 125907571876035) (lf 125907571876035)) (lf 62129454243913) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 100059182333963) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 8412634130898297126964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 7010483400919983849484) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098570)) (node (node (lf 42334217805837) (lf 116561655005256) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 9150666034429723279432) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7969786154746709934100) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 10182981059645083369476) (lf 6863008536317934354460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 134699570495500) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 792723701350400036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178773)) (node (node (lf 6936696433977169445004) (lf 1026932871938015272) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325087) (lf 7305658325498614562824) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 909828286778523704) (lf 15369789603) (lf 15369789603)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 9150611980239078457396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 765688909446594572) (lf 40136939708425) (lf 40136939708425)) (lf 15906726117)) (node (node (lf 647185) (lf 136353669906516) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 9150621000632472748108) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 6494001593950499291158) (lf 14295916739) (lf 14295916739)) (lf 66527500640313)) (node (node (lf 47832447049751) (lf 954848891365916700) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 5460866824533992112136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 792724800862027814) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3440925)) (node (node (lf 10805829787) (lf 1117018059967332392) (lf 10805829787) (lf 10805829787)) (node (lf 104466222547104) (lf 792708308187611144) (lf 104466222547104) (lf 104466222547104)) (lf 130307497435301) (lf 3539285))) (node (node (node (lf 13221798021) (lf 1032232) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 1053942375477149750) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 6789095454835348815892) (lf 119310502109321) (lf 119310502109321)) (lf 110621361574202983892762670)) (node (node (lf 3288473609) (lf 128658162139236) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 1117009264277127252) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 6789122479731647971354) (lf 117112149942421) (lf 117112149942421)) (lf 8523604031)) (node (node (lf 10404098780955983101962) (lf 837764092583575592) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136351858475188) (lf 6272559592575707807752) (lf 136351858475188) (lf 136351858475188)) (node (lf 14966939803) (lf 8191246172719034187814) (lf 14966939803) (lf 14966939803)) (lf 3195179)) (node (node (lf 10805813393) (lf 8412535047308448284716) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 7969903241739952013320) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 3457383))) (node (node (node (lf 9740205152083120300038) (lf 126455917625396) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 837764100167843978) (lf 954873080621727816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980293) (lf 7010501419716539875348) (lf 13758980293) (lf 13758980293)) (lf 811059)) (node (node (lf 10134659219) (lf 85768349745180) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 9150621013826612281444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 747685506053357600) (lf 122610110882003) (lf 122610110882003)) (lf 3211529)) (node (node (lf 15944730714125) (lf 963870381587218472) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548475) (lf 6493974564656153624584) (lf 1548475) (lf 1548475)) (node (lf 12913153249393488019486) (lf 972870984980430890) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522869)) (node (node (lf 1351717) (lf 1053936877919010860) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7305577262904345001996) (lf 117111747322053) (lf 117111747322053)) (lf 57731273269289) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 9060728843) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1035922480751755308) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 8781316788803793485836) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738601)) (node (node (lf 109960827576454) (lf 116560447045686) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417261) (lf 1053952271081799752) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 738671709728833556) (lf 112713566560397) (lf 112713566560397)) (lf 2007251)) (node (node (lf 12013723795) (lf 774704904257503260) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1117019159881777254) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 6494001601647080685604) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 88521223397517) (lf 963872580610506792) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548461) (lf 6272631650169745866760) (lf 1548461) (lf 1548461)) (node (lf 53332690018337) (lf 891809490222497840) (lf 53332690018337) (lf 53332690018337)) (lf 3473723))) (node (node (node (lf 1335431) (lf 128649974775819) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 8412670159695316156468) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 7305649320498383061004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407546245347)) (node (node (lf 112710479126669) (lf 13690994764) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 963882476886474828) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174915729) (lf 7231979442191768993812) (lf 16174915729) (lf 16174915729)) (lf 7986667575)) (node (node (lf 117108525670533) (lf 8855274910680699322396) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1103503964429336596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 882795693897973796) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 1302559) (lf 1117009263874179112) (lf 1302559) (lf 1302559)) (node (lf 12819341489) (lf 8781397851398063046664) (lf 12819341489) (lf 12819341489)) (node (lf 15772442787) (lf 891817186803892286) (lf 15772442787) (lf 15772442787)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 12080021544) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 9150666023434607001652) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 8781478918390379118604) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 1187979) (lf 128657222615126) (lf 1187979) (lf 1187979)) (node (lf 62125695672361) (lf 963886876946251860) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 7969786155846221561878) (lf 1728707) (lf 1728707)) (lf 1121531563521802424)) (node (node (lf 84023517546408279781031942) (lf 1026906483659112476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 6124949611188743929864) (lf 1515577) (lf 1515577)) (node (lf 1117012018962530504) (lf 7969822193439333613606) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277089)) (node (node (lf 12819095707) (lf 131949851967528) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 828737105206640648) (lf 5033730115) (lf 5033730115)) (lf 1099008066820014244) (lf 3162463))) (node (node (node (lf 1122439) (lf 11543511084) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 1053942376819408950) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 99740291179273090748661770) (lf 693635713455046676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16108085478)) (node (node (lf 1187981) (lf 15436071014) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 1035953265466703968) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 7969732114849716273178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991345)) (node (node (lf 102814874558611) (lf 1116987273641295912) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 666607518621007880) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120960373571738) (lf 972868785957175334) (lf 120960373571738) (lf 120960373571738)) (lf 3457325)) (node (node (lf 2886000675) (lf 8412553061706957799468) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1071931485487693832) (lf 55531042054213) (lf 55531042054213)) (lf 1071983720075411622) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 1106016) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 7527091336166825705524) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167502018) (lf 6789095450437302304780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129453998121)) (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 8486529204579442917448) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 7969741118750436147220) (lf 14832738445) (lf 14832738445)) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 774704906270769180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1103463281693196296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 747687705076613156) (lf 122609976631447) (lf 122609976631447)) (lf 3293453)) (node (node (lf 88521223348365) (lf 109957605818408) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 7969732104954111623176) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 7969849224932702535736) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1026919677798645812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035937878814244998) (lf 6789149493632830849036) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407411765419)) (node (node (lf 6346382602072256233604) (lf 13691240524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1053954470105055308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955087179920) (lf 8781532965983954173972) (lf 131955087179920) (lf 131955087179920)) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 9150485866255372320796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 134700912672800) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 6789167522324991524902) (lf 53332287348809) (lf 53332287348809)) (lf 3326231)) (node (node (lf 6375612447) (lf 117656200593448) (lf 6375612447) (lf 6375612447)) (node (lf 12819243169) (lf 765686710423339016) (lf 12819243169) (lf 12819243169)) (node (lf 57731139018789) (lf 972885278631592004) (lf 57731139018789) (lf 57731139018789)) (lf 3440973))) (node (node (node (lf 11074084997) (lf 13690830888) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 8633977046484216512566) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 882782499758440460) (lf 119310502125765) (lf 119310502125765)) (lf 8855504637150434525356)) (node (node (lf 1302663) (lf 15301640288) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 116556689047636) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 8781478923887937257494) (lf 48933972254741) (lf 48933972254741)) (lf 2007229)) (node (node (lf 819742003734659206) (lf 8634103132980131954716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279119913) (lf 7010393326728413020168) (lf 66524279119913) (lf 66524279119913)) (node (lf 136354006204616) (lf 7969849215037097885734) (lf 136354006204616) (lf 136354006204616)) (lf 3227943)) (node (node (lf 14966841503) (lf 7379508371979579588652) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 855758702970912776) (lf 14161584323) (lf 14161584323)) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8412679170193105797178) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 7231844334202947633172) (lf 15772246211) (lf 15772246211)) (lf 16175194349)) (node (node (lf 11879587985) (lf 16107159664) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1117019159478976608) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 972862188887408666) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 10671579283) (lf 98962489376808) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 6493929528659879837704) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810589) (lf 7305703380186586021930) (lf 1810589) (lf 1810589)) (lf 3260721)) (node (node (lf 15235063971) (lf 7896161321232462676012) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 6051198665889813790732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500755045) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 819754096684089396) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 7969687071156861091852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751488355205353373736)) (node (node (lf 1400971) (lf 117660227125306) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9150620998433449492552) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 7969759133148945661972) (lf 5302214727) (lf 5302214727)) (lf 1108019663920054450)) (node (node (lf 46732801122309) (lf 8486313007608072929308) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638441930791) (lf 1103478675124649996) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 6789194542823244169252) (lf 135804653068439) (lf 135804653068439)) (lf 3260687)) (node (node (lf 121506840682637) (lf 1117002666804314152) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732412989545260630046) (lf 6789149491433807593480) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 882806689014251576) (lf 15504023779) (lf 15504023779)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 117658213859356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 98964503003188) (lf 126455045701766) (lf 126455045701766)) (node (lf 1646665) (lf 7010528436916257636364) (lf 1646665) (lf 1646665)) (lf 1071986469458493610)) (node (node (lf 7527046286980775231620) (lf 126458065109076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 6125057705276382412822) (lf 5839167571) (lf 5839167571)) (lf 2039929)) (node (node (lf 954862087519248516) (lf 954848889352650780) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322647) (lf 1103500669115629636) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 7305703377987562766374) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 4228112407) (lf 8456503336) (lf 4228112407) (lf 4228112407)) (node (lf 12416589985) (lf 7305703361494888349704) (lf 12416589985) (lf 12416589985)) (node (lf 1603336999258325028) (lf 999917871512141912) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 15301640232) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 918834387998048310) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 6051225691885624573972) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574823)) (node (node (lf 2214731789) (lf 16643981408) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 8855491114249139077204) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 972859989864153110) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 134156258083004)) (node (node (lf 7896026205551422750854) (lf 1053928083168247836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 5903624711100845686792) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832722075) (lf 7969876236634862157862) (lf 14832722075) (lf 14832722075)) (lf 3408169)) (node (node (lf 10625756950164884652048) (lf 810742499382820908) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 7969885227341442498568) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 3457381))) (node (node (node (lf 9740205138888510980100) (lf 117659824472116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 954873078608461896) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098199620) (lf 6272631656766815633428) (lf 182524098199620) (lf 182524098199620)) (lf 974931)) (node (node (lf 1543675923) (lf 900805692213231644) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869924) (lf 131949851967584) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 6494001599448057430048) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 1286173) (lf 1116991671687872552) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 5903651732698609958920) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 8781478934883053535274) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 12013887651) (lf 8412679162496524402732) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 6789068428839538032652) (lf 117111747289283) (lf 117111747289283)) (lf 62129454243881) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 102263909990440) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 8486421107193269551156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 7231844329804901122060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545429098538)) (node (node (lf 80999653353768227677749252) (lf 117661166649416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1080973870188331080) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 792714905257377812) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 99516339626131) (lf 7822239228152575868956) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 1103512759985618956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 828752498369429540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195157)) (node (node (lf 8117414157133615939732) (lf 112158642372648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 7453232278088559411208) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 972878681561825336) (lf 15772475619) (lf 15772475619)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1026919679543509044) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 7010555458514021908492) (lf 57730333745223) (lf 57730333745223)) (lf 15906726093)) (node (node (lf 385055) (lf 14228111444) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1053954471447314508) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 6789149499130388987926) (lf 14295916691) (lf 14295916691)) (lf 136905775325369)) (node (node (lf 10256632915856606773254) (lf 963856088607408156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 5534653800828964536328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 7010591501604692099110) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3522845)) (node (node (lf 10805829783) (lf 125352782102568) (lf 10805829783) (lf 10805829783)) (node (lf 104465954111648) (lf 7010591485112017682440) (lf 104465954111648) (lf 104465954111648)) (lf 1099008066820260036) (lf 3359063))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (node (lf 57728186064937) (lf 1116992771199860790) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564270217) (lf 7010456383720266088468) (lf 14564270217) (lf 14564270217)) (lf 132507192090855)) (node (node (lf 3288604689) (lf 131956697071716) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1026938369496318038) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 7010483408616565243930) (lf 121510599237829) (lf 121510599237829)) (lf 69826438225983)) (node (node (lf 10404224882845061103626) (lf 900814488306286632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 6493920521460625080328) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 891803992664358950) (lf 14161633435) (lf 14161633435)) (lf 3244331)) (node (node (lf 88521290514576) (lf 8855256905078282829868) (lf 88521290514576) (lf 88521290514576)) (node (lf 55530236715075) (lf 909801898499457032) (lf 55530236715075) (lf 55530236715075)) (lf 131407143297191) (lf 3309929))) (node (node (node (lf 79174032212100) (lf 131953475846196) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053936882281627786) (lf 963880277863219272) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832738507) (lf 7231862348601457147924) (lf 14832738507) (lf 14832738507)) (lf 679987)) (node (node (lf 10403094675) (lf 1026906483658653724) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112755220) (lf 1035953267077333092) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441748167) (lf 8781397864592202580000) (lf 119311441748167) (lf 119311441748167)) (lf 3227913)) (node (node (lf 18143888187405) (lf 100062001020968) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 6789122469836043321352) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357382309134366) (lf 999892582744703018) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3359031)) (node (node (lf 29139809902627) (lf 1116987273641721900) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840344261) (lf 7453151215494289850380) (lf 125907840344261) (lf 125907840344261)) (lf 66528037642341) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7427744eb8d3a13aa273c69d09cd13b634e84ec8107019c041430f8d3e0c3a189c69f06250c3634f830c8d8b1a643624175812a05d2218c06d086110ce03684329def1aa470a4de98d3e37a277ac3d31bc9148e0278522847b01ac11e4ef39d3a01d2721c1bf00d2390a2d2c5a5006d3bc63bc87678fe21d9a777c38705513bb632486d69dd701a40df814e833b0e240ce46c18a861b02774c4cf110d1b0635586c09dcf0ad406f82c88e5301a40df8728827f06cc031831d027d3b9637581d8886b01b421a4ee39cbe1e2a770c5831dbf13042b3478d8f9a1e3276ec6d507713b6e18d87528f571e3c3d54ed981d6034276bc2cf01a11cc63fe87309dab00cc20b4ed3812a07247614ed181fe00da767c06b037e0c9c0a74ecd837e0342765c035082d1d763ae82749ceb019c02780828e2f01a406840c58e2e0312722c04b00ce391271ec04f1bb537e60278df880ff009c00f807e9c4739d40514729829e0074711408980a2022238ac05f018a017c38a87f90e5238f2764c79b0df53b1e02f8ec680fb017c03e4ec78df601f272dce5b018938de15c8e369d8b03cc75f4ec381e60342760c79d0f531ffc3d44ebf812e0342388c05f018a1c443fe86fb00f20014111457f8dbe15fa72ec0c51cba05023cfc0c50e221c543fe87f90df61e7c03b8007083d3af618e87529d7700ec051475f9d021d7a37fc6ff0ff23ae63b682cc8047009c01182849d6f17a43344eb588a612b238dc71b01893ace02f81409d6305ec0ea46ef80be1bba757c7110189088e111822c9be737cc1664de380b2378a756c05f048600fc03a4eab9d021db2754c0db04920acc3a94ea780be010422480769c4f033c7134e41834e3a9a3a9c05f1cda1f343a9822b002200147204e6d80be1c0c3968e6c9cb7396c1174ea78dbe0e62752ce5f0e69391e00b80c51c8e1bc23b1c7cd0ec53a8e03481cd0a0e05423cbc7f90f2d3a860f582aa8f4b1e3c3d24e759cea031274fc1eb04311c4e38980c49d3b3a0c0ea4e5183d2394274dc05f01aa027c03b8e999d021c2a09fc0fb027d09c61b082709d2f023c1384e958dc223aa749c05f01b606ac0ea813f1d23397c3a24e8f80ce01347114e8b80ce3a2a387c7630f9a1c3a73ec09301ca0a8c73e48e991d223aa3acc7790fe21d62518c6e514611c6638c80c49d1b0b6c17c4e8b81d639a2744c2db05ed23a637088e89d0f071c1d14e2f81c638ba38fc71f0ffe1bf272bc0e11cad0d9616d83648ebb0314723875c8eb71ff43ad4e8580ce3a123a7c7f90e9d3a16076807e9d071d14740c7f90dfd39fe0bc81d49c6701840628e5d028d0d9617b8e1706c91e1640187848e131ffc38442cb9c660b2a73ec055015d39c6047806303ce39c4139874d1cf71ffc3ae4e5b9cb61d3a73cc0631ce139de06280a11ceb1c443fe87069caf024c02580ae8df31e9406286f90e351bce38a80c48ddf031438887150dde1bcc37d879f1cae01e2739c7f90f3d39c60f3822c9cb3018472c4e6f80c2037412e80c50e221c5437786f30df61ca4736c075000604fa735c0f101a139a6026807e9ccf06e4732c061027d398e04c80d09cc339740624e599cb2031272fc7f90e5139763948e5b8ff21c5272cc7171bd604fa3b8c06b01a11bde37b87709caf001c2104e2f8126063c71747258ffa1c9272ac061007e036c729c0751c63031471886fa9ca301ac19282348e6f1fb439b4e4f889a104a726c1c101a138f611a8315027d1d2e71e874a9c9706c409f4e498ffa1d2a399c7ff0e651e6e3fe879a9c8f1ffc3894e4581c201fa721c0fd029d1cae39587ed0ea1390609f80751c7f1c9471ec7fd0df538ee3ff871e8503025c1404e398dee1d4a111c753018a1bdc38c421b8436007c111445d88ba021271bc1e7045538d61648e33818a1da4718c7fd0e2138be02980ae9c5b259c37089689c57032c1d14e2980d6389e0f48234810b019c0424e25804200d410c4dcb80a2372a711c0e900fd388634e83fd0ae2139a70bce170f0907d60f981f50d2d38361c485751c19200634c85450d811dd640087749c3f1a7c170830e9c3b1ab434c83590d89386e6f380369c33015410e477f90061dfa70bc8030ee51fd63fa86808f6f1fec3db46c38d321b0a70ac6990d811efe40187be9c270dd41bb82ef04fd38464fc86e514091cf639e87778ff61dda707c2d301a138360ee80a70341382e1c486d69c131a6c2df86d109cd381e25b84d09c0b007401984109c0707b40f583789c030de46ffc09703d609fa6fec1eb053609f26fdc5150a1a043a6fcc06701d601fa6fbc6d503be07041dc4df5825a00c410f4df38e961ff43b44df187020de23c4c7fd0f1137be1c386d6885b01b421786af085937b63d08deb8fda1caa6f4c37f05c60c326f3c1ed03de1a5a6f2c06d0859378e184812c9bc301b436086a90d5610d2040c06701e2117c04046c78d521b1a6efc0e91bbb06fc0ef4ddb81d23766033807e9baf0c2409b47c78ffa1f1a6eac0fd025d1b2634c86c88a47019c07580828a3b148c346851c9ba7070c0ef4dd18a3e14743578dcf80da11341e5842e9b9b019c22a842e9b97019c076845b0101372622a842c9b8f085c10780369b8b19343438dc38aea0e3c36b4dc1871236fe2ba86d68fa720043e94dbd8bbe08f225fc4bd097e00da11ec1f10479) (q (ReplayFast.packedGroup 6 0x1c7c08d4ff1892202cc32384b09fdf1bc437e4e5d80c239727f6c05d006d3fae0f2828d1d2d3fa62d08fe78d621a5a7f2c2cf070e193405482aa9fc70ac40f2828904e53f8624f85cb08413f7e0e2810502ad3f7628184329cc306ac73081449fb70dc413e4fd981ca02ca523c3bb03261b5a51dc39b05d20dca4bac975147625dc3018a3c947718342ff897092eb291c4ba860714753f5e6a3831919813f562c785b29fa712dc29484d29fa31ab436141378982158a098c137003a04c27e7c4bb09cd3f3631d86d69f970f4c2174fc98faa1f927d4c59d041a170220ccfa908f5103e207802108313f1e07380b29f8b0f342084fc39c2a3f0634585c09f7f1df417b4fbd8d2617127ddc7b108f53ee62b584bb09d13ede10983109f6b12e427543cf8d2217042df805d079e10427d9c3850dad3ec61c2830e9f5f101c2e24fad8ada11b42b04fab8ade3e9a7d4c7e10f593e9e0b585629c1310047044fa58b3a00da7d1c59d0b3600da7d0c4bb0ac13e7e1c086d6830704540c14f9d85a20ef27cdc5990b810d9e16d83669f331b0c1d586749f2f02440478f958b22188a743c3711d0d3e4e03187a31ce638e4379800d04593e46048849b0f9d3e3e00e82189f1b15b42b34f8b8796113c6f24f3383aa3ccc04f4f8980ae02c27c3c7090f393e161e4844308423b2403c4f83856e0b0c61f4f81838639aa1cbc2b5072d3dfe02080dd04c2112403c4f7d8b3e18ca7bdc2b50e321e341cb4f7981b211d402380a29eef010421e84211eeb3b2403b4f73809602c2331c6710cc53dc60e2810502e93dbe333859f0cc93db608582e302e93dae0e2814e8ebf037412482b903ce1d7a7b4c0ff037a06140ba4f67879614546f24f278c7a3c9a7b2c45f010d3cf633884b28b4b169c2d24e2f8baa176c34b42a7876a0edc0778e2f031e014c15382a301623cf42b8869d1eb53d8e2b986d687af0f5c1ea86969ec30e34186475d811e0aec1b0875c8e971d2c116413f863a04fc395822a9ebf123c0cb80b09ebb3a6c2084f5b876a1b5a7acc45308653c161538f049e03012c73e82a31e013d5e0f18ead0e9608aa7aac2e106193d4e018812c9ea30ec436b4f4f80ee3d3674c80a09e9707340a74f498c7e18e27a3c5990b7d3b360348ecc9e8b19cc36b4f43873a03427a0c1cf1d853cfe0e780d09e7b04bc09b810106193cee33386650b3e18e279cc3c5083d3cde02e84108e2f072c38b4f3583ae0284799c7090e853cc674d84149e5f1ec423b4f2d8636392a795c337065e1a5a32dc2b30b9a19b432d4f298a2a10ca793c5990c713c96390870a9e4718ec31c4f2188b612b2781cf031c6d3c7e398815c9d773a043908e5f1d7601da78ec2db06c5005e0a08deb002d3c6e24684ac8333066436b419b81ce066c24780b08dff1bfc03c4f198796104278bc03508253c566f3821c9e271a6436b4e918b0e13d40eb8e9102813c46116874d0eaa1e543d2878f07de108c29686149e1f13e40a34f0d899e046a3afc28b00761d7a785c35f07453c262b886d69e0f1d2c71b4f05892202ca781c7510f060d42780c0b30aea0e240cf4e9d9d3a01da77fc70d0e8e075277ec0e7091a02ca3afc2730ebe01d277dc64105553aee08d852b02813ace38186f705913abe07881de9d5306540cb86d69d370f441e786969ce301d471f8e4a9cd31dfc3b94e5b809a376272ac3890341388e07884ac8687013c6ec433b86761a3c1a14df78d7a0d4a38ac06b0e2937d60458e228447018c1114de180c6396a6ebc1ab1ca909c6047827090070ad4166457f894215fa3ffc08b1d351ff634c8de08ff715d46fb47f980b237d23fbc06d1d851fd60d58eb28fe706ac75447f181163aea3f7c2b91ce11fb602c8dd680f3017c03c407580be01d203dc05f00f501de02f807682b702340ad422b80c608aa051c08b014509ce047827282bb02340ae415f811a057a211c065084510860328420813f022c04f44678122119a20fc065083d109e0328426884b0194212423180c608c2116c063045908be031822e828f01840a3414180c205020a1c06102850516030814488cb024423240a18116028213ac08f04e911a604884688d831a6436047eb80d239a23f3c7fb0fe91f563fd87d48e431fe439047cf8ffa3aba376c7fd0dd91e9e3fe87ea8f231ff43d3477d8f221df239fc7910e7d1eee3e787ba8f671f3c3d947e38fe21f9a3eec7f10fb91ec63f887b08faf1fc43eb46f590061bd23f0c8030fc51e3e3c787e08f8b1e3c3e247998f1e1e623e6c7cd0fdd1f7e3e687de8f971fb43e547c38fda1f0a3c1c7ed0f051d1e3f687468de31ffc37847958ffe1e523a4c7ff0e911a063fb86808deb1fcc34040178dea005a378c6f1002d1bb637680169de7036c02f8ef29df30d840d982bb072d38de0318e369c9703ec0308e4a8d8f1a643634dfd812e37f26e4c06d1b9102de04980b68167024c05945c18d361702188c69f062136f60358dbc846b01ac11a4471813211c211cc06b047108de0358236847701ac11d4285812e0a1213ec09704f909fe04b827e8507025c14144e98d3a13a2217c06d085d053e034814e82ab01a40aa415780d2055a043c067010d02c604980b0815f024c05740b5812602d20a9c06902a5054603481508b7f1a6c2df45c78d36171a2e1c69b0b85171634d85c489df) (ReplayFast.packedGroup 6 0x4406046808f06cd43fe13f803508e143f62818f8a8527081c14950fb82d6438287cc2e9067931b627387d38d1a38523abc5f318d9099e1338fd50fa61d5a7bac031003a087a3cfc79f0002003c7ba50f7864608e287ac7cf001e107a879c5990c7a1702878c2e306fe0dd2877c3c5084543b607380b4a1d70a24773506d83c609041154d9d83ce41b26bac059026933966ce8da10c3635d2611c3e91ff1305e60b8c2319c9182e300860aa1d3182c549860d1321182e307860b1379262e1f483e71315439e03380e101a1439622f906a9ee703847b950e383d60872870c4bb0ac5437e34b8e9b0b4600da860c3cb1bc93ef61d1837d06f1342e3179012921307c413f4905857e0c5c6f048ff9a16092486048f587163ef2479c8f311ea2414102890891eb0804101891491e723cc47f820711e943760f48238a1b709e41544ea59d4a057a86cc057015d41e62e89078a1af15c427650d5830e02c2853c1e3214d434e32f85e6a1a306ac06f8e5ca19f08642e250cd82fe3cce06b8f32982f05fc0bc8c16a1971a3434a8344a19306e4863c4f90281431623e82a19f72104200cc2a10031430e265811aa183090c68c40198032009c1838218a17f05fc06b80a0a17b010c0be811aa1771c8439a50b988ea028285bce150d1a13a260ac04301ae305285ac5bf0d2213b2859c31d0fe542c614780a29013094440450af8c86415280ac7bd0efa0bfa6d6c0dd04920acc3e78e5d0df6000c03a4bd1887e11145e84daba02a36ac2258daca02b111c80a50ad887a110c2208daea157079c1114e79857239e27abc2431ead42a65ec843917a92f4e5e98bd6a14f08fc8424bd397a610ec5f15015889236c2792c7a11ce637ac379800b0281338e2cb85c0977b2ef45d24c21857e3af22f5c3a50dad179e2f5868b0bcd30560bf8f2496ef2ddc671817d18412dde0bf8179182900a601490a296af0f242324b43836240525a0cb4116ae2cf40bd8b5496832d045a1817d16ed2d060bf81791681429610385b89e4b0284792811aa147191431d8470a143190c2df509f808201dc1f6c3ed213b1e5437e509b870e0b441e050998d5a0d643614fbf8c961b5a65bc4f7196d3dde1e28f769a17342c1298d36977308fc1218bb89b6b3efc7ea4db38d5a1b12395c2310e56051a6b5c38903bd35761288cb2902f205c6b48d5d0b9635aa40bc8171b6617346da48178b9e17446dd480f901e1b9440b4bbd847e2ef284bc24b171142561bf86d696fb2dec1258b7c99ef09441308cf6a1270df41de509198f2321c1308b58a11f15bc36b508d993e2d7c1288c889a2f09241218d169f7b192c1098fbd0619422e2cb85e8a1133764843c01f04690e5e0d68396a10b0acc1115083850a09fc174908187020dd283fc1c50a16054283ec56f034941ee1e28439083d41e6160822ca0ef15cc273506b809641aa22ec05108b941d60108029005e00d425f84ea9a0334041248cfca0e703e40be815c8ec70adc06c86f28e7307d411a470f86c20a2c39c815b0006004438747398e721cdc3b1870d04e2001404f4dbf870636fa387c2b10e1d41c61d683b306e541be26183db0d2d41b615c8230a0d7038404150698c56419e1ed8470a0cb1f843b9506382a20d1251dc37d147520ee43d883b022a22d2640cc81190613dc62a406980d2054401580d0a0c3218404e882ea0bf0df436b505d8d661a5a82dc43508c140c602680848cf30f9c2c885b08cef19dc33c9030a0b313042b08fcb0a49415e0e08ebe899b19ec26685b6a0ab165c2df50538f661f627e2c5c10b7e01747e2505185ce048c188504f87ea101401b4ed5803a3b52826c057016d412e5cb8d41087a350a824cd2f1a8a186c6a650478b2216cc7dfcfbf0fb5411604980970c96084c156474b8e9601e2821c385061936462a18c5e9aa31aa43614cd39b22334c18d8d50a0831aac3614c6b8c861b5a62ecc6b18ba05ec5fb5029a0521dea81fc7d70ef13e161c38093012e0b447c2503d85b20be281dc3a3077940e62c885b2a06f1644137861e9037204c372881aa06b1504819c6ab1c2940ae04c80950ad640aa818c4d3205f0be4816c77d0f7940ae25d8566a04f00ec03a4f858c8e0aaa3c3c7e30f0d337e3eb85b098db080c7ea4c1d892e3e12608cc11204e31b40be8c1c9823304466f4fef87923fba7d9c69f1f6540a63dd84d29d33026404a8ede8fe300ec03b8e990fe1317e35586c49823317c0bf8c10a04f05e40bd8bf8984705f4611502583e208da811c5af1321266e75384db9c7e39921dac0ef203e07a411a86b1043a0b5410c86430b2e16fc1d783b505c23d6c34b830f067e136c0c98dd4931b015c05943e5934a266c1f2898c83ef07dc0fc8696a0431a5c0fc8378a03f07a411b501d9f8e0e3c058501b8b06032c258501981e612c280bc5d10849405607d8e5ca02711c4808c56d026d403e04884990f9d403613082471a95402e15f81bb0de5402607282990165401e0e3837102e940160778e4ca007070c068500184fe0b5431d86329fff0a5c7fec1eb04f9091e1238bbd049a34f2123c25f048e09745d24ffb8dce1b8454f4fa789823e9a7fcc5910b6d3dd67ba841e8e1f0a2c3874e9780b204ca387c09f0e1e3a5a7fbc5df04713c360248f0c9feb133c29e471f888e133c38f80769fe703dc07d8bea8e3f))) (q (ReplayFast.packedGroup 6 0xf66238803500420f624eac5950cb218724bbcabf0046118c51489770daa155c1bb83790d1e28d45178a1b0b220fa44e9809d08f61eb43f0861d0ca23e624bbca290046118c1be8f13147a28844ea83e9013a11ec3d787d51846080c4bb4b138ca2178a514c6e92221289634386d693e324f4372893692af27d437289f092a728a43728a249293255c3728948926723cc611493192661b94498494792a61b944a3491392361b944894b0b82d6417c343856295e71ba48894abf804643fa533ca0914ce02747dd8778955f2abc3728abe94cf28245798a669613295c3728a5115e627aa52bc9ed14ae2bce1038aeb85b20bf2555cab10dca2b02530cb050dca2baa522caab0dca2ae2518ca311489274e4eb86e513a5286e51186e5143528be51f86e5145d292e1be82e907360dd251bc09d07d210647ca494b8266068a1edc7b308f50f661ed83cd219d02ae02a80b080470e0401180ab07b2252a4acc31f1cd240f24a6c7d90fb61df43dd892f925e0bf24a5c2d105520aac02a80e7016124be33f84d48fcf308c829847a87b3008c1c083d90fce23a688a86e50dd22b721ecc02307020f643f3cf130aae09dc1688b23125e24aa1ecc3d900462c2c168892a87b30f6447446cd96121b9457946b98b621ae426b43d984ee008c0558471006600841e68135129a28d41ec81150b0b2564372894a87b311c41e6826b08c616145758ab115f216447ca83e90fca32b436e86d9194e32bc1b6866906e20f642b18b230d9a297c16c86a10fce12dc57086af20dd16163728b0515823e541f487e5195a1edc2c284d6946b292c3728a34929b09dc13584630dd21b8451b8ab3129a2bb41f481151f2a2c943f28f9f0eee155c1a58b2314c12c2e2cb85bf15af0f342384a33899205cc2b1493f840a3f52266c4cd09a124be40286a915ae41a411a8eb6925719a433a482987d2381a410c2e91fd120161e984708c4b3e543128a3e815715bc0b58b128047008c2b68f9f0d3602aa14fc52d127d02ae2b68381013237bc1688fe50d0e0aa41558563015605c40688027043d008e2b6892b0046201414f856d14662c345858820900b0a7c2b680231f3e1a6457b8b0b0dc220a214fc805165a2014168892f09060a7a403c3871f3920160118099162e05c425380d1100e1b9440249b98c2217e44dc4e178132139c27483cd1da137d601083cd09da371607f812c9597371437186e51595371656d86eb159d2bd65858af70dc61b8457a4af796162bdc3738af896171b9437586e9161532963728a498dd623ba519ca4914661b8c51b4a498dca1bac5244ca3806600840994ca18fc63e5259dc021043d2ce625b87e6966b12940684b338f761f62597c3db079a16fa596c285165707e40f585c096530ffc82a4b2781e212ca591c39b21052b5e84c8b2295a32b4456b4b23846a179a2a1c6ab0a86146a590c6a90bc52b4632b8ad0963f1ddc17f4ad38caa19645694b1d822a210a58dc03705e22b562628696815b2c6c2d840a98d061b5a011c0a915aa008c056838f01322c7c0ed8b1c963f008c056838f0ada06841c78165163b0a1406881eb15010d9e1b38e171d112c6e7e4862295ab15b40b58dc50ac5194e3298ad48c4b165432c8624963307ac2e240a9815215b42b186870ada37ba58bc56d1627158c3438f9e86970d2c81e4b119942329436f8ca2961f06f40684b0d8d3237ba540c2cf055d25d60308e6092ab045441c492da02a135a054c0a9125924ee3558548925b026449690e70ada24ea4a7c1f1050924ee4968f71070e1b5c34c86890d060a1401381f11d7e0d140de835d07750a7e1c3829e925f007c142492d81960a14018817492571a6c6f748f78a6a14dc2948a808c1b14d4294889e859714c4458429f855e07ac10f40a9815215b4235826b0132118c2398287070205cc1b882770dae1a6434d880f221e00dc069803901e603c423e80ed094a129c157866503fa01644a7897512aa0a7c16580a30e163a04306817f127518365968b2b1efe2c42165cb19161a2c6c58f8b171f0606ec02f826105950a7e34c8115053e24ac2c886230fca1f542db83e711ee24b4306892e92ab2c9c5918b0f16522c840dd805f04c20b0c165c4a10cda0b2a4a7cb2f166a2ce458e8b3316262cec0d782b500be12846fa493b91f224ec306893892571a6c34c90e912a10a7e34d8699129e24ac302895481530a6414f80a90132403288acacd0dc22b3a806d0e72019444e370894ca2231b8451b510f82e20342873d007038e0094068500d877a06f40ef470f856a1c3a780c06f20193a460d78e908ebb06cc3ae4edb81ca3c02680c24d1db533de67b8d008ec7022c3b1500b80c6402a86dc0db03ad04fe15f813ea17b024c87350b18c82436a856c0f92179011602290b09a2f093468b4daba15a36aa886c1b502bd3fc60738ff0a02f127c80b51078386160a138c2bb04e1200e06f88028aff06ec2bf47ff80761ffa87dc56f220d43de2b590faa17f07cc87b507f808642fa822c1bf02a14076082907e9f4f17b47ea4f9b81ce40727cbc56f1f4d3dae0828f6a9ebf190c7cd4f0581ce3c12413c0e31ebd20961c590448337014c0cd4821904a208441391010f0e3e5a885c6470c76191487f8471220a008405b5109803e09fa883c16b0ac9441636986d1220705ac2b1869506f1) (q (ReplayFast.packedGroup 6 0x8c32386450c42190c2318115015a29142c8820705f20d2c35489e104361de409887e30fce32121a5c6e115550be6322864705f218743728aad161241944ea42f98dc2191455540ad822a191432186471572081c0568ac105f20f9c53a86c115662aa47e987bd0c3a1df452b42f9822a25347fc40ad8b22118c4cf87d10fb61f843be8f9513b6295a014c0230c8e191431087b5083211ec1f4802307b6118c08a80290dc202b417c87af08ed02b63238542805311ec23180230da210641f483db022a191c3228621015a28cc32180290d96102c4f1834b14163bdc29389670c4a24b21a5c1150d720d2c1358ca10ef111ee23d80228833106401140ad8c86191c231841908f602b448587e9121d02b63238463022a02b437086e50a861b343e887e113aa27ea366c3e90c8e308c10282f90fca27544b242f98eee1edc26b84d50a4e19fc364834705f102b608a86450c86191c2318a07015a282c30e89e30d9a1f6c3be896720791b366118625840a25a230ec2e914760e6c356835912120cf2056c3e90b221ae42f7826b015911ee322864713d5106632186471c210f6e01186470c8a188448984630046191c88586430c8a2014310862507b610643d986cd07d2164418a809d08f61ebc3d687d50fc2308c30e82030ca2179c4bc86d9189a0f3484384168f670c5450e8915013a086c4b8813110762fbc602825b04aa091459e8bf517e20b4c84444198c86191c20c86cd0f66246c48b87e993aa1f943ea89328f670fa404e847b0f5e1eb43ea87e11846080c4bc89d512e51b363228a1a87b7189401186470c8a1884321846307b61b345078a1312220fa404e847b0f5e1f54611820312d51b3601186470da228cc01486cb08171ac404c8a4b1476157c88481f7104200da1edc6250046191c32286210c86118c1ed8a0f1426285450b891107d2102c4ea46258046191c4e94621a1fe44121edc0230c8e118c17483db149628ec1cd816b04d6242431087e50fd21f543d984190d9a189452186e114811b363568359067918962ca862507d216c423d85ef013a2462312c64514461b8451044198c8628ba1edc6450c86292c51d816b04d60f6c50f8a39146e245a205c09d08310f6e32c8625144628fc48d87e907d202741ed42d78b8e17042058fa48047008c16b856d0e7e23a235dc2d905ed1a0e81f82fe814f0e0c2b68a3302d61a142b186910d2a38041ba85c5090e102c13f81a1014e009c82b402385ae15b401186798d36417a011c2d70ada008c585873f0b0b2bcc2c240a7814e252a011c2d70ada008c74a873f0d99008e01182d712a615b433c86bb0d062614103856d0e7e04544f686e514be0b6417e87790fae3fe41f384a3151527b653482d905fa1de43eb8ff907ce128c5504683822a118c4c282070d0527864bb82fe8d07417c51d839b0d0609ac4848f9521f21f941a38b1e930b1cfc2a146bb8ada278233cc1150dc21ba457686bb1402081c08a89850ef21f5c33c84a3151926161a582ff069e261235dc5910dd21b84500820713da1ddc3ea82ff0d7616ca4f6c4630fca3e544edc26b1475255e34a837a92a728a42b6873f146919e63028678920f130428d447987d202740c143d9840226c216bcabf0d0a0b5c4f8802307b20b5c55f802308c6254c48386e514760df45648957040e2a8c04e88e91e26155c52c837905b21a3c4ed87af08f1276e3bb82f712ef0d1c3614907917e0b5e55f868505ae252401183d900462afc34282d71226118c3da8931128e081c1f48c230fb21ecc23b47e78db218723dac90f0dca241a342c56f0706440a16bc02307b2008c55f82d7146204542318aaf0aaa027434286e514762ba410383e908f61ebc52e877715d51a1608a8b0107d228ec533455594121b944fe42d780460f6416b454394161b944ff42d792ee045455f88050046118c59187b513b61b9434286d50aaa155c1bb837907220b5c347869305d2150c04e87e714b61a844f682f90ef21dcc3f1877f13aa0c7c57382250bd127b61a489b08a871b945588a4514a22c242c882070d421de43b986f50fae12dc7fc8aa707ce150c539468580462afc4bb89db0f6a118c59181150d0a02743f389e186fa3c4c5304685957e201423189e10b22081c51d837d20be3c4c341868514aa0b6417e87790fc6275430e8b131579278639f8ab693b71ed42318023157e25dc5918115100a276c36a85550aae0de416b82e913c202743f38a6513da0be43bc87b18f6211e24f6c349137d27865608ab91566295c10387790ef61f5c3dd8ff91fa60f9c554854314e9276e3da846300462afc4bb8b2313b602743f3873f1609276e39f8ac08f6b118c0118abf12ee04544f587b50daa155c1bc82d705d2278437289f913b627b417c87790fae308c501c20512c527b61a4896293c328144f183e913da259e1a489688f6b008c55f897708c62c8c4f581150f6a0fa451d837d1e26278416c896713db0be4797877892cf0d244b347b594061cfe34c905e8307045423d87af0f6a1edc39f84d5030612d40ac856293d727b437289ea9647045437486e10d722c8c04e8aed0fcf081c1f487e696472ae451d8591040e295c3bc87d7133f16cc303899e8d731b8408a8a0513da28ec2c883e913c60d2c3bc877b0fae1eec35c4b178d62178a51ec52d0a6e2b7a4bbc02312ee) (ReplayFast.packedGroup 6 0x54251dc5990b822a8451d4aaf8c861702556c1eb05052aae40780d0928f1a4c0f6894695530b8c1874a4b94960eb4878835c91e32aa446c86e911e12aa637086e511ad29ce32185991f8a29ca553c0311f1d2a8e6b08bdd04923622550c05d0b7d2a661e68036869f0d3c4414a8d80161f3a545c0f7028129f616882ae94ef03944c685c694d31b8437488d8869f0d3c42e490b8822166c2e0453585a20a1415443418a6a1b8448542738c3609ca19ec341067a072c0a844c38d3629a434d8a45098529661c68a5894eb34145f18d8b19ae1fcc6b3416182c2067c0df810e94e71664321863903d62902534c2e120b9299e1b0884a94cb15bc264816914bf11c42b3416582ca158a52ec6e5131d29666e38a3914b1296e3588a350d2d296608f830e94af00f403b489f953217ec4cc479f8f3e2e2c68b8d088fd3227c3f442658402099252ac2011d1129461a081090d2d141627e85051bcd29163598ad494871704349830c948309f431c4a3f823e00da51dc5990c723a7c2e04a3985ca0b9c01b4a3585d628d250fc0571df91e7e50f879e946f36e46d486df1b6d28d617680369467360c5e782491aa528be5178d3b04c22e8a517c24b04a22eea514c0631b592886828831105ca00da50fc253047e2e5a50ec1290625245e5e38d810492352a29dc161033914e62b984bf006e048427445358a6a14e429d453595422b7429a8af88a7314e429b8a8c8c1b183448b479f9a66345c5d9425f80ca1e7a123c24704c6097c1278b948203040408186969437190436b4a0f941e34cc1288bb2942f15bc2b0475d83ce1d7250ac4c90ac5283e1258261172d282e320869b0ade417a504c4810dad281e35785e48a3714847a5851a932b0f2c21845ff8c0a181c2ff8994940b08144b04a0395421b8c54e4a0186b60eea4ffc57309d10bde0f58e188347068c17b49fd9c1e0f024f1c42b0bc5029e05386e113c5168e2d180368f630f743d849e393c623624fdc607136d27c61fb84ec93db017420989eb806a08724f1c6e9014f029c46b80a7133f1b9447847078f221c1a415c52d11811eb63228dbe8d0b233c30ec6e511c1029e342861d014d1a161c1857513a6254c34289e10dd61b941c1816b0ade029c7cb8e991c1a274c2c0882b01a11a1630e87ad194918761c1816b0d09068e81f8ff8814f187434c80a7070605ac2b7905f0c9e1eb43558f9709821604770899f05e2053c0d147e1818a1f2c2be47ad870605ac3d686950aaa12ec2b789d50fc1068e355880508e2148401085410345278635589db86b61b0a4eac57513a50d5e35683570d85274e3228f12933f40842aa47ad82d60e0c3d68faa908f080c423498581d206922e9c2290ba525e610386ba92e7150477b497187ae10d24a9c8d5129b1b8c46c47e1803e00c40d1468585c60d6c4a940a78d0a1f8405349498dca23ba4a3c5bf00ba08623f0c6850fc1245e4a6889c8a5714ac45047e187060b8c0b5837912e243c2053c7e1014e251c1c1816b122e15bc34d89730d56130434b856705e225224b9c38302d61eb63d6858292e315bc0b5839d21fe3b8487d44c38986371a4b3c10902a5259671d879c92a73804186452b8a5623024a6c52f1161252e1ad893b8d8624ec364494988e200840d1c1330345060e16c82010305251e57a856f07061f92053c16b0ade029c2b249338b2e170a498c64319c5068e0cf81a301c602ca497c01f006a104248cc69b0b2e3f9a29dcacf0a7629f248bc6930b3a1552485c8d7114614d445e47ad819a1eb247bc2ef06e514ce29988f7113e22f2299c533122e242a299cac3159a14cc53b49178a5a14e453f49159bca179a487c8a50dc2228a485ca8b0a562b821bbc37506ee025c17748eb812a025c1bb489f8a6214ec44f47e9914214cc46042ef85de0bc401b47e7812a024c0d147e58d3631aa3f0c57307061a6c34286d70c861f843f2840109551f9657b85730956151463647e18d360e0c2b986d70c861b8c3ecc6e511a91f560ee83bc8fa3190c78947b78d1a136470a47b587360ba483147b384020bda3d8c4b509cd1ebe6f285e88f5b073c70947a38c922ca2342c69b0c9236fa053c68521fe192405346d991a61b9447546cd8c8e3e7a310cb2f08e1008e01184bb0ad6158c31090f71bea11c235cc2071405189601980210259168e35885a30d2d18862a180228aab09fc1bc45438d3a19142b8905e88f71a4c1b9447980b6104a23bc6af0d2d0d2e1a5827e883308044d2440b85d20dea1f0c7d70ead0f6e34786c28697167458c418386920bda011c023015b22fc37288b2805313e460140238046191432384630c4200a44a486450da228c4056818308f22aba0c1c64316021b9457440ad8c8e1552014c0230c8e191431083db005202b40c1820707d2308c3ec87db0f761df44978b1d0dca25520c1c0230c8e191431086430306251a17cd02f09ad060e05683db0052008c32386450c42201488586d10cd6118c08a809d03060f841f182f90dc21b941a5861d081617240988bfd1806301424e84210c261f7c3d1440b8c86296c5738a8505b21a842ca89d50d821f9459c8ade8697190c53042f980461b441ed8029015a118c04e818307c604543218a9505f22c143608aed15ca3f4c3d887b885f3008c32186e915d902b601186470c8a188449883db0052)))) (q (q (ReplayFast.packedGroup 6 0x92c5ad4bbda16218ec8984b95977a2e5460c9096a283133c21c889c94f316bc53c51318daa44e2858d13f1c2a44c455981c921612e565de825504b609145ca513f8d561a342c18ab303923e3289ec81b1c1d44ee4078e0ea2733ecc1c48130a26f229437288a0a26b032c2c151339fba10cc2898e14a26315042c1512f81d60222896c0eb010d3f167e2840ea257007c01a8414a25311342df47e782520e342b987e6a24f026404b8f22983719248934c17982e306a893c571080e2c2a778c01b005a087a644c25104c232226e1c28d051631e2564c37d1591341e3268dc28c2f00ec30b8c630f1f1e3c3824c1984a2098412d8d06981f29547788ad497b7173c5ed4b8982fa30625bbcb77181d2d265a48b89168a0a245a54b8985160a345c451258c8619d2891c78f0ea944865f785af17f5425e84b8b8497272e4c30d8ba6975305ec0eb4b879002105a5a4cb49170e0a3c5d4511f898215a216bc64905ad447632485bea237191c78951199f9e15826f8c27905e205cc6f85117812e02647934c3b84f20e0461d82ad01ca02c288acde91552016413d4e578532395a889cdf9078121ce4398887022a20ba888c6e910a927e607b81b902811ae60f48c6a87b31ae41ec89f8a21f1e6c3e0510b9d923902884c48301ce12ba882c70920fd440e37d8074a1ff3b2403d50fb8f8614f4374853ea1f3039c2468f88933f06dc545496f933e235a47ec96f022a23f243bc877106e045445843458d620d1213dc27904f608722e9c6a50ba533366a58ccd063a364a132c75904c943de34e838f1ec5439e102834905b2411a870c5031de93c5e00f8f16a1b70b9418650cf8c96170269ec571080e139a561c1c915852ef669e8bbd172134f669e82490486347269ecd0f04a634f25b9c05f00c201945b950bd8da21b4c0d04eb39fd2094c75950b189763e3266ec69d0ad61b5a4f3c6d10daa0aaa070c04b01c1273602a8fc692bb279c4e6820512b931ce02d84e6959b167c56649dd98e627740be8cdca0df19242e3410381fe040c2b14ce18ae613b2639c17f13b930360bf8179181931a615f822e98cb13dc5a143ed80820f1c23a83ed18c7035403c479f848e1e7a60fc57109dd304e609817d02f2307a609cc1302fe3382607cc0f17f9284e5098bf098b33794010808298373004632817b18e5303e638817b18c5284e62c817b18d1277660d8179181d272e4e58a13040227724e5c2050406272a581c6091605419e1248c34a0cb0e1418483c09fd300fc7f4506384c201f23fcc3090ff141761248b38a0a708ec11b832903e9414601d809e91c31b84470502f81f60502810c0fb02b940560fb827ca01b06ac68b4ff985160ac41644ca996c232a42218caa9fd3094c03a4fe786b61b227f2c44d21813f561e4849708413f4e01d80769f7700747dd4fcf839205d27e4c1cd02a93dee02e803707f63dea7e0c5bb1ef53eee01984129f5700d40198faa9f5f2104373883e9f570bcc74d4f6581da3d927d4c1f104692ac60828ab09f4b01340994f9d87a610d27cccf9308423e5e007801504453e5612d8b5a9c1b18f4706465d89421972777c6471ddd3e362368f8c9f1f03f40a94f8383960552765c1152079088602e8ecb04413dee02e82209e4b0f6c18686d31e490dfe1bf83108857168421585e89eab1a4483385669e9f15bc7894add8d3e2b72539c63f1e2529062df8a4108fa29ca797c59f0bc93c967e086c29dc30e147704f0f88de158277ec3551c3d3b861aa8f549dbf017454c4ed18ba217346cc4eb7837a02547354e9d83ea08e257bc03d01f205e406d815d15ee01da74cc31b049a38da74ac1b909ea2a2a734c49d20f504763938e3b0239398607680671e7d390624b83c9083d38662268f669c2703e40d4815c8503111c23a8f4e83f30a0413e81f90c6538462c381af21b51c7e01e871e981706c40a043a987521b5a604c1b91e1d2cfe6058b3f04a23022706c5990c6938062b590e09b1f0c746c74df59b5a3a326dcd03d1b5b40b47e94d89840a068a6b8c70100ed3586347868d0ac61b541ba4d3b8c5e11c268bc0db1d39330e2b98e0a995f10048504cad86320c5c6614ca785b61bd2650c64705a219d2636c64308024152635c5df046d2b3631d8acc989b19247d74c43839e42f261dc3812161011606c804482d315bc0b44c238c963ea2554c37f15512f762b58fce97a703f48224bbb85863902523c389148d2ece0d68f7a974701847924b4383562a2a59cc7510e022cb603a800504592ca60468b42964b016c702812e964704547464b1f87161b5a58cc05b08212c4e14282ac950302945404b0b8126026424a4b09812a02642b34b059b562f4a580c68d0d1e043a070c0e101652be62cd83fb0b7d1c3e06c870e9217242c2e3433f8d261a2c19f4af78e661bf2575c5dd0d2d2ba632f828495cb016c0994167806e059c1bb4ae19a5a2f8c1218d6695bf2174372885494b3085c52c4add85c23fa256ac26f05212b3e02c8218959b197c31a4ac9812a025c1bc4a9981322a62561c1cf06e92b065608d7118860a3468d4ac195820a241478c3a958330a41458d12957f28d45034a159dbe160c2b245f98c2217e44e1416982d22852503c4c120b924565038914957b3ffc31a4a7394e63d7a55cc26f06c52ade02880849567032c2564ab1838a) (q (ReplayFast.packedGroup 6 0x69c7368bbb8f1a2eea54cc0db034e032c22184f9093a097c16182b50576301c5fa8bf30ce21bbe14b82d483a3419c0d38b3d011a07445fe85cb093e110c377908704b607a45f741d183a604e40ac81d1011a419c59e8b15153200d40f4914317de10d412d85e11bae07d424d855917fd2a6607d9067167a421c24d8bff1532408a881c66d05992a661e981a7019e206c59e8b151c520c544cd8bfb00ba373c2268a99146a17645228de4a10f03ec04681a70e29419e59e80bb057a0b0c15b8bf317f22fd40f881cb038e2fa45f583a120472fbc01f825b1ce23c4618a8234874338a41d08ffe9d9f017c16085cd04463b263e78005220530b60369198805307040e78bed185a300a013c1f117e607a45f7802d004e3b242ef820900522ff2764c4f1006a10d45fe84f922fe300a6edc2b1130703cc5fa497d864a3b245fb472985622fd407987708d8b03ac11b8dd917d201445fd85c906762fb40758c05062a3d946008445010e11545fe84f7211a37b4877425984b2301235ec31906762fb40d5845f0d7a2fc40f18241057e08ac09f875117d637ac0a284f109f2300c0e485828d7b455c076839102720d1c843833f07ba07f460285c304b210ec811433ba32e3c445fe833b180a206c0338f651802372c35e8e3d1bb6448400f801d1d9e2fa427b823712663e0428e89aa8d7b30147888bfd232e3d94600843f23362fe45fb86bd0d8a1ca45f484f7063225ec4c18d9112f91b1660291971eca30045fb86bd1e222ff46e58bfb0676466c5fc881b00ce0c5471e912120ce2fa46ed8339003e1b144de8933046d419e0db84f720ce1cbc3d28e691f02300a8cbcc05233a2fdc12c9196a33b301471e8bef04aa0edc5fa4f1181d2467219dcbf101d20cec5fa8f11233f2ff48cec455010d3c46602824b1eca30046e58bfb078a10fc2e782b301d2376471e803917de44840f18f1086773d945f8881b01d246741db83af1d9a0cea8cecc01180a0edc36483af17ee2fe418b824f0d7a260a8cdcddb00ce03a40e0801b01a1466640d80d0a32f38f45f7519586c2057a395c00b001a1caa7f1c1ab035a1d265f4833317f1082610480ed167908260f281fd0bbe2ff460285c901a600fc221825b00f2307437d86fd17fe1d6c079874917ea0a247f182090c3237cc89051938b06300a8c8cbf7231f0eac5fc518d85620a24759518b962a00c4085918b0d2e29143578238a31700c42eb8236a3131e6c3929189062a0ccc0a28be8a31336f411e8bfd0b9210948c3c443180946166008bf70d8a1af442d5183886e034c0768b3d2303418c602517f839e160a8bcc3710ab6073c1d18b1522f145f6680917b87562fda8bcd0250d620cb42ec8696a2ef17346025175802208b276cc0671db145ce1af917182ee05d28b7c1ad056a1f3a764c44304c61084764807ca2db023c15d86f29d8b0acc15c8bf51d8a2fca6e4c3d31b913fb674d8feca2d701ac58a8fe900ea2fbc01c81e9008200dc74d8bfaa2d3173c602516781da01fa014cf3f00511bfe24e86ff1805459603f8236a2c7173c125822ca10f421c04151619c522fba8afc97117f942ae031871b04461eac00a84689d73023c8554e75820a401a730c0ed1cc210dc73a4e619cc2037c71e8bec9cc3301433682c122ba398475c515d84963012730c5d1093e39cc3a78421002a41e26f9c47d15ad1bfe24b8bff0132398232dc66d0496206c159865b0942300c6f980051cc21bfc59e4df38cda173412582b31be608b267bc5cd19ee1d2e000800d0e953af675e8be8a2b73ea45f95159839605542838c01087e30128abcdcb17f5455647e8668a2a7127c6038f3f20d2129c7b7515181ea3baa8a7c2451bf22fba8a6c7f717e9452e2e883c5093e109a8a4c2a3143d451e1c780a50349387e1868e1f18bb016409749dd93ba31728a2c26104a634b2284c50909fe1a5a8a1c50d0a2607d289fc0db03a944f600f80cb1bb1290652088bea267146434b513190c620b408a885e82cb15bc0b250b186c209d284bc3c51fc142360d5906789ee0512778c6e91361343e02e84168fe303543f8413580b604d267bc2c104a21c42678c0931de20ab2656c1c7021d32a623984ac985b12846eb4bbd890620125c5c6a9170b197c7974b7d8026107a5bdcb4b1a3e352c1218bc696972d2c128824517152d2e684825b172d2b3611d8fa91599095e12b8d0f04c62e1212bc25704b22e92507c347195a334a48bc917141e2d2c1258b46941f09441308c2c922f31148338b52848f091c507891696f333dc5be8b8294832c74441498f928e086a4c4cf65172925fe073848f095914162828cf104a22de2282c25b048a2dea1b6c63b0d32141489f8e1521621b5c2a484fd101e42641b68675194203cc89e84ad08fe18cc31b8693158607e21b6c63b0d3244fc36b86710b02154c2b68e23077a0e8c47e855106d923f6349862d1f790db634b836d0c711416520865f226644fc70a86c31eca14145de90b121320e941be835b071242344c7897f134626244db88fd072a32a2846c6e510b9290689f86c30c760ec433a4505a27e385436190b10c761a6428283b10cea197c82984fd0a91141689f8e150d863d941d8863b227e385436190b10d322e5418385490a0a0df41c3821b0b32290260cd08d18322d9c1248c929913042c0ba4c199912) (ReplayFast.packedGroup 6 0x7ac8908615147a0fc21a9c1a7050a09fc1af817117d6158c0af869501f642040e58be884b30f4c0138bf104a20e6458a8fcb1dea10b42e4825917f6010422480790df6392473c8bf306a6404c260817103ef07dc14243538b3e18bc2f24271804e2fc412880bd0732300c24c8bff04e210dc22483a084e30d4c60380bd0732300c24e8bfd04e23b1a1d0c25917f50e660138bf1034e07340e78be918422fe21a9c0bd0186009c5f881a70942300c0e681cf06a33af45fc422f8186009c5f885cf093a08bc60181cd039e2fa41a7c31d17f109c672487310e4a030c0138bf104e2172473c822d045e2fcc0f08011069e2fa418e8bf90382073c5f68c030fea126427884f517fe3bd42298c00869f069c0e281cd17d6300c24c8bff0c5e0a141af815e84e31c943ad80bd004e2fc40d3834f17f209c460181cd18422fa21a7c1c10396071c0e78bed17d23fcc60187f5093213c47ce8bfe84e302f4061802717e2069c2bb849917fe0f4c7ce8ebd038a2fac8098d0b0c322fcc0f390b084b311f455941f381be03745f6833b167907460d381cb038e073c5f48ff3218e300a0a6c2b7220504e603d844908862fec6e78bfc805306fc0de8eb317d1009e0e880cb004e072c0e68bf9180600a459e8dd9003e2e8c60386df10b900a60148027037e2fb406d805f039a300c0e28beb03962fe40e881a7019601d437d87010e063a043ad87470f061bdc09c82351f5207840f48bf317de43ac8b6827117ea128414382d50ce2301a09cc027037e2fb40e68c0303a2069c18a814d064e214c5fb835306a2076417a857b069d00a601380cf019a2c5401f804117de2fec0f48237046a1ac419881491fd9009e0e88be90742301c09c8027005207ca09cc13908ae2ff209ccc0504b20c5419d8bed0742301c5f4806103a2069c8b382370d8a1ac42ec8bf501be0adc33683990272051416686f70e590e6660382b706762fb406f831503a2069c58a832506462fe434b88030ed21e247c8839917fe1b7c8ab445784b20c5419d8bed0742301c5f481a7093e44f43628bf501be0adc4cd897517f20c9409c402797d207440d38b3d03e6036c0138c0108ae05146f5870100fa17762258c04874307445d180cb003e37645f481f317d2009c8338c0083e72fb40e08bf90386300c0de8beb03a207cc11a8ba3062a301c7258bbb0e5907ce5f681c117f206f45f581d103e607c45338bf2804f2cf40e880db0742301c5d181e917de00fc03a86fb0e4a17740d381c7004e3fcc0a043a1967a036c0e881a7153200a435e8001000600fc72c8bef056e0af42ee8bf507422fca35ec1d10052036c0d386bd00ea002c26d46bd80be07440d380db005239c47298beb0586071c5fc4457980213d46019199180904e60658139180213dc8cf413984b204e45fb84f103a2115c5fe84f91806073c5fc833f0d7a2fbc0f4901f17462c5a22bc0cb08ae316212cc0cb2111074606581d1211207448b28be901960c9c5fb8dd9009e09645f75165a32e45940e85197819608d400f81e91bb2307459e5165a2ca032c1198139180a1b145fa825506862fba8b2c0cb22c907466028b3d04b6098c1308bef17ee2fd47148327064a2fa40e883b717d92e8e11b8c0518d62ff411a83150b92069c0658ba3232e2cf4221884d2332300c24e919b17d213e403f8ded0289466e24e81bf17da036c7bb845917f546660e681cf03862fa40e88beca32f30146ec845d009e24cc8908856974731ac5fe8237180a300421f8235062a172406591971746300c0e681c317d22fb40e884f7211a376439780510f4a43bc5fd4ba398d62ff411a849d09e62e8c429814d17d1465e60081cb039e2fa428e8c0309ea214a833cb3d034e07a45f7803f183a419c5fc81c10396071c0e78bed17d23fcc60180db09ea01d471f8140a0cf2cf40f48c1d03e22fcc0f9839120ce2fb40de8beb14cf0dec533506787222cf40f48c1d204a300c60281cd03a22fa2812c58710a930765f7825b18092e8e27a81a7046e08d463585c9062a2ff46028145087e1cbc3d2807e9533127c250849b17fa300c5ff845321c101fe27c842480530c5406582351f5207a45f98bef011e0af454c802900fe2cf254cc315046a007c0658dd90bb9266e0d382c3093e25d427c8c0303922fac7f9808d1cb125d65d18975011e1ae60078bf3084e172481245dd980a074659e80db17f2069c06780cd162a074460385dd04b6098c5f78bf703d238a480f86b906520c8c18a85d717fa1a5c54c8c0303923fcc4cd8bfb09923fb22eec1d1180e2cf406d8bf9034e017c58a9067062a38a45f7803f047608d47d480750b9217742ef8bf31d0207d45fe916d183a12745ff91578ab2300a833c1d1180e2cf406d81a720ce2fbc01f8e7100ea2fac37d81c90e4a300c0a284f109f213d45fe8c010bbe3d62833c1d1180e2cf406d8bf90d722ff42218a9900fa300c37d81c920471c94759ce4b17d52a3659e826117f20ad406d8e2917de00fc759828705122fcc0f88dbd047a09fc5fe85c90c5e30745ff41d1967a036c0e88beb0392300c250906717f2069c06780cd00be2c54811825b04c62fbc5fb81e91c522a6480f831506520c8c5fe85d90d2e04347f68bfb1d4e266c54686faa047300c2509023062a38a45f78dd79bae421e7d4808f17e5408e5fc8c0301b6))) (q (q (ReplayFast.packedGroup 6 0x34413a87370462178c0828beb03660e441048bf10212041c07a803300620d3c13d8bff08420e648ca8bf284f700cc118851904f62ff42f1810517d6023400381b304122fc40318107021200ac012802701a20d3c38d87ab079219a430c84688a3308c42f1810517d6023400381b304122fc40318033020e04240158025004e03441a7871b0f5609d439b839101ea00c458a8c030bb22ffc886836117e60e6431686190d2e11a41e48bfd0a3210d22eccbeb084215fe238856d0ac5108603186190c5e1d745f9434f962a1084601849d09322ff45ff8435069e44ca210c027162a09ec5fe8421092e2ffa210c667094e41a434b85170b0509ee28a843484eb00cc083810904621c040828beb03660234003820917e2018c2f180c50056009401380d10ede1d441c880311d8603b45fa8b3d04920b34335827517fa125c5ff86670b9239e45f9862f073109d658a8e2f230610ba118c0250056009c2f08c07020a2fac0d9820917e2018c046800704ea176406286f30f9639cc11884f104f62ff48a5901717f610dc55b9187167909ee27885150afe300a118c10517d6023400381b304122fc403185d90e321f3471c8231180645dc36f839104122fc40838105000e00c4013865d0c320e645f98d9d062a0552118c20917e2018c0828beb011a001c0d985d90de639cc38c8e39006610d45fe85d104f62fdc18b8905046241b48ae824d002a2fbc5fa8b3d084210dc291427b9f9208245f885d100c604145f5808d000e06cc38c8e3907220424083801d00622c5418a832b1b3a08c46f0869717e6078c8ae908317de2fd42cc827b1ffd176608381050942127c24d8c0317fa2ffc6fd8f9c84eb009c13a86af0d62055213acc07020a2fac0d9839104122fc4031808d0212041c00380f500622c5434b859f07322fcc0f383610d7a09d430d8bff0d8a176406246c5820e041401980250056009c250849f08e2300c5fe8b351bf6379235ec0f50ec2176639b815e87330a14840827e841304145f5808d0212041c0038b150d7a0c5419c83330d2e2fe40d985d917fa01941cc86c50b3e301c104894f093e2fcc2f187190f1a3be22f1c0250056009c2f0c0d301a1176635e810702122c5419c86970062176411b44578bb2178434b40078062115c11a8007180e115c58a82ed0bc6132436245e388ae0e660188236800f001c22b80310ca20b0c15e8bf917e60e6411a82371efa19041cd827c8733115c0188235000e0af45f9863105862fe4328839908ae00c419a85e3046d0e660038457162a0e645ff87690e52301a3b4c03300623fdc2ef862b05da1da2394c02b004e0adc8a64399800e115c01884630e520bb43c48bf906660e643d18c07057a2fcc13e86411efa08da3d1c0330bbe10d4262918b021d1e26176800708ae00cc58a82c30576301c5f985df0c5a1da6522843487331ca422b833317d20bb418a80bf01ea00cc012802b004e39946f5870107321fdc5f98bf501a20dc48c1810f098a37923aacc6b180d1ca622b86bd806208d2003c457006208d422b8007180e0af45f9894f05860e6c5fc420985da041419986bc800f115c06180bb00660074012802b0062009c58a80d10e520a145f982b105762fd45fc8ed9167a08dc2e485d70bbe08246028bfd17de39447148bf7062a296c199897d04c604345f480071ce22faa394c02b004a115c019801d00622c5417784c9046e1b162eb8aea8d7b4204484837a88af00945f883a1804e3b121ccc72905722fc21a9cf0b22190d461d58bf4869f18ac8094273875a2fb2138c02702a108be18d831d232107460d580f500063fcc8b88ef2827f036c03b4139857a09ca067c0ed010d00a61288c04804f009c5f88029167a30141178bf5229e00a459e833b17da0d4460081390e5e04fc5f481d117fa115406741d1804e2fc484681d1069d04fe1178bf500522cf41388c05004e2fc406581cb1bf22fe45f78dd9057e078c010813f04590d461178bf500522cf422f912c84e31d5409cc7a5019e30140148b3d004e2fc421b845f08aa116c6008bfd17f6173c87784f309ee04e4601422f980a00a459e833b17da009c5f881a704960acc06f80cf086e117c22a845b18022ff45fd85cf078a3e64117849d0eaa300c3d281cd084613dc5f4413f8b92173c6e68bfc819f00a40678b3c827307345f440cf8196021a014cc05004e2fc412880cf01b62fb40df81bd03822fa45f58bf9063a00a409f872d1bd6001471c87010272172463440cf84e2009c5f88251034e033c5fe85cf08863e6415f8bf903a2096671f807c819f0d4c12c8bff0122009c5f882510732300c13881a7019e033458a8ecf180e0d4460083a11d4e3ab403a8bfb17de00e40028f8b0796373c35784ff0b92175434b8223210a0bbc15c8bf51ffe2fca1d0c02717e2018c0d380cb0df6403c1598f3d17e90d460138bf104a20e64601844b06a10d4e12c8bff0122009c5f882510732300c138843708a630041a8c07d0df63a04392900b17f2072c0e38be917d613d47f98c0a84b3009c5f88251073209c40d38259086e11345fd807d00821bec37e87030e621e543ef83a1180e0d4415c82b317e62fd431783530cc50d460138bf100c6069c729808d17d607140e38350874309441608cf686a710a42e4844d17f6114c6008437100a11cc23f87a306a6) (ReplayFast.packedGroup 6 0x4245f88f1102122fc4117806317d206e40628bfd09f201fc5f5810d0216001c07a8031162a302439787a50bc638cc0478091001e2fcc5ff842706e217244a782390c620cd434b422f97f203145fe80f500c62fa41178c090e5e1e9472f810917e206e427c8061000e178c719916d0d7108be084827b17e104260318be9045e0c740848bf8845f03145fe822f180e17440318be9037213e400380f50bc61cac719410982122fd40318be9063645ea117c22f028701fc5f58031011e02445f9814317fd08be2f1806317d206e40628bfd09f2001c07a8e5c8213018c5f481b9018a2ff427c800701ea07cc1178b3d06762fb40848c071cba00c4047809117e62ffc139862f050904260f9806317d206e40628bfd09f2001c2e8915d021109ce03f8beb018a2ff40318be901ea0d7c1b88bf9063a30247718396845f07cc0318be9037203145fe84f9000e09240a5d1690211050e3178173050904267c98f97084d01fe0628bfd00c62fa40308007011a06c41398bf102862fd408481f30b92052c60184f9093a1c6c3d2807f084e10dc00a83c504462fec1248ab71679052e1178bf90056050c012810904e6018c0ac8b01018a2ff40a5849717fe454c2f4414b845e2fe40a18bf5004e07cc0318be903620234030800701ea1c4c399814b011a09cc5f8806317d206c40a18bf503e604242e4800722ba3782117c143045e2fd20a1c0250056009c761410980c62fa458a802702b22c040848c0717ea050c18a827317e20c745fc8435180607cc0d88007011a01841a787130e6603d40138352886b00ac0128033003a00c48aa83a3163645fa1a7c06317d209cc5f88143063a2fe418a8109180e05640628bfd00660074012802b004e125c5ff86690c5e0e8c1778fbc82872fd41398bf1018a2ff40318be9004a00ac013822f17f2050c37f80d101e22cf43f98bec82872fd40f98142845f09cc5f8806317d20094015802701a203b40788b3d21662fb2084c5e3018a2ff424f827317e2018c5f481b1011a018400387191c7208bc5fa915d021241e47648b3c845f018c5f4827317e208bc0628bfd093e050a139c15900c600c411a82ed028f1324087414380c62fa40d8808d000e03d472c40c58286018c5f4843517e20c7418d8bf917ee03140d58272818b10d45f8806317d2050c18e8bf906362fdc1a8806317d20d3c59e80c5028e172400380f5006607cc1248b391bd605042788de5086e1d2c388443584f6050a1a7c455003a021219bc23517e103160628b3d004a00ac01380ed01a103160628143062a00c411a8336818b0d3c05e80c1028e17240318be9000e03d4019807d086e379427881411bd62ce45f885df180e301454c80c4869f00cc07a80c100c62fa437d8725028213c46f2802708a6300427a9192828f018c5f480f5006610d421784f108aa2cf40a380c1017a050471f8468828f00cc2178455167a018c5f480250056009c1a78c03037217840a3434f8286018c5f480250056009c1a78bf51e8203cc5fc8771063a2fc21a7c033085e115459e806317d2009c0f9814703562fb40788c2c866f00a45f84147806610bc21b843509e2018c5f4800701ea050472e8deb000235c20a1c01d069e050c0428b3c82870cdc5fa8033069e379426284f1085e018c5f480f50286140c60181b9028e37ac0f985c900c62fa40038b1520ba2fc422b85df0216301c5f584a11651050e19b8bf503e600cc1a78de51802050c6f58701180a112c831434f886e0d3c6f5870108aa2cf419b8bf503e64602234c44d180a3a9c5fd434f80c62fa41a781b9180611a40a1c06317d203d4278814288d3009c2c1434f80c62fa407a8e64866f00ac01387f684f700c47884231980a14643a9420984c23012084c1f30ba2429c7308bee818b112c6004063804a00ac01380d10d7a09ec5fe8109180e00ac012802701a200cc03184a1180614546f28b350952406a031c10517d606a41048bf10212301c8bb820917e2018c0828beb011a001c0158025004e034406980c50e6e12141188bf901ea052c6f0427b8212301c242802b004a009c06880d304622fe41048bf100c604145f5808d000e03d42e8849f01e22fb40d480c51bc21cdc0a5c3151e16057a084c4850056009401380d104622fe41048bf1020a04240838033162a197413d8bff0bb20cdc1a786970c5a23f45f98315029638dc3a687a908d10cde2ec86670cd6009c082823117f21214015802501a2034c5f5800701ea0cdc1d1835f1c1e2fd4166876b0e664434601851722fd176658a8027020a041c084823117f2197413d8bff0b9238bc2ec8bfc84f718ac317827b0d2d19760158025004e0344084810700662c5433486650b9238bc5fe85d917fe129c23845d9890a00ac012802701a2034c1188bf904122fc40828beb000e03d424b85d9180619740d486bd81e22fb232ec08d1bc23e6418a91588bb3018c04681b51bc2031418a873706a511a630c859f08d210d41e48bfc890b00ac1048bf108431464602427b866e3ef213ac4850dad08c613a87370462178c0828beb03660e441048bf1011a04240838007005600c40138b1504f617247178bfd180a14642ec8bf30732108430c862f18062ffc24e90aa8bb306cc07a91948a33009c125825117ea3b6459e4421873218b434b86af0b0509ee0158025004e)) (q (ReplayFast.packedGroup 6 0x3be035800f17d206ac35e400580522fd4006800f17d201ac0698067167a017c3e786f31ca628a437d874f000a13c403e822d086e10742e4843317f900a6005800f17d201ac0698067167a03bc5f681ab22f9003603580c70841002e0078be900d6034c0338b3d17f206dc005802917e1002e0078be900ce2cf4035800d17ea03bc5f6800b1c522fbc6eb814380ce2cf47148c1c801b002c0338b3d001a094c124814b17de07a45f8400d80d6034c0338b3d001e2fa45fc81b7001a30845f8400d8016019c59e800d007e4582006c00f17d22fe40db8067167a017c03580d3001a394a03cc067167a01040a1400d80162fe40078be9011e00040068bf300f22fbc0f5814b02861bec724814f1c522fc20a7c31d0455052e0338b3d04920cda0a1c06b01a6019c03a8b3c80f3002c0078be917f2019c59e825300f22fc418e881c80f3421c005c00b17f1009e7328e3f1fd1002e035898300f202345f5800b062a003c5f481b700d6019c59e8007004e03c45f68e651d261cb40bb878d02bd01e618a800f17d206dc03580d300ce2cf402f87cf0de61d0472f800f17d206dc03580d300ce2cf402f8007004e03c40798bed17ea392c5d98beb22e644fa014c02918410056079806a801f01ac07981f3001e2ff42858c0100ce2cf42ee8067167a2fd403c8bf102861d140f9800f17fa1454601850b180201ac06980f117da06bc2c381d8801f2fd403c8bf10566019c59e824903e613c40a586fb0f3639240079169045a0054211400f82961bec5fa807917e20acc0f984f100ce2cf42208c0122d2141c0078c028297019c59e8bf500f22fc412481f309e201ac069814b1806141c600844100f9052e1598067167a0924035849d029606bc35e414b80d6034c0a5407997ea07cc03580d3018e019c59e8007004e053c359832706622fdc12e80790df645aa03cc1d117fa019c59e8bf5004e001c0a7832717ee09741998bf9056a07cc278806b01a6017c3cd8c050886088c03c8c011d46300c24e81bb21e9088e0138007029e0c9c0f986b309e2172400791851d46300a0e8c067167a009c003814f066207cc359806b162a142c28883d71802115c217843700f23012007c49d0f3601ac0698067167a017c213800f01e207443e740d188e6119a035cc0500ce2cf4068806b10122fc2068c81b01a1019e076881b00ce034601380d083eb01446ec415f82be05d20f9c00704e1013e027808483a306bc5f641bb837206ec3a4415f86be0e5a0a2cbf31fc60c545fa81f3000e009c0a28bf9044607d40af832706520c8c5f4916b03a2136a0afcbf5028a057c5fc422397f22fcc04a8beb08160d8440f41458562023c7f1831503e6001c1998325066a0cb45f48bf71cde0514405916a828b0c5401386fb0e021c943a3814503b213c42bc919283eb3f8c18a81f3000e0d7c17483970f161e347408e6d22d60ce45f4415f83a60e441df407980f22fd40af826117ee407c5f787030dee07d45fc822f17d20c9c111422f8df607d45fc901f17de1c0c37b8725162a06dc111831506520c8c0a284f109ee457a111c23d17e603c48758bec83eb407c5f780d3064a08f40f1d18d17e5057e5fa826100f21c043c1823b062a37da03cc079203e2fba03cc03f01a604fc03c8bed04a603bc5fa4143849207cc740807c821b16642e2410997e6401c5f540c588b212b203fc06b004e206c761406d88863f82031c44d17f60104602881b086e01b401380d10fee2cd406980f117ea201403c8bed0cda186437d87030f4e1bdc32d880317f1009600c8c03093a2ff424c8bff167a009422984ab180a11f45fd8449109900965f69025180100665f68b3d017a0304061802500d6018c5f88bf51a0219c45fb918f00da2ff424b8bff017a030c060806b17e234045fb80c9162a0c747ab8bef05aa006415286d708fe12c2012c81b004e3b0c0124063804e01ac0368bf117fa1fcc8598497062a2fe45ff855d07463fcc5f5835f00c500965f68b3d17ea00945f8807f17f2042418a8bed167a03040138b150b06031427886b309823fcc5f5814503ea1c9c39687330f1a1bdc0af8ef906be2fcc142862d202a281c14383231dce09745fb4109951a3012062c027162a03142c1407f97da2cf40128bf1004e2c542c1807f018b15745ff849717fa177c8a1823680ff009c2c184f1017a001c7f98beb00c60d7c3fa83a31bd60cb419a83250e022fdc12e916a804b009c3f990b3062a2fe41d1835f004a3fcc5f580638182160c2788ea50fe900960138b1506de15745ff849717fa160c28685130aa638bc34b905f0c4e19a2003c0c517fa01fc5f58007093a125c0868c02800f178c0318be90212300c012802b000e06ac7c08bec800f08bc0318be904e62fc40a1831b17ee09ec5fc80c517fa45a4003915d06a1001e1398bf100fe2fac0318be900c2001c0188eb904462fcc0f183711fb62fbc7ff82871c6a2fd20a1c0c517fa09cc0a18bf084f703145fe806317d209cc5f8831d028709ec603814322d2001c1398bf1005610846f0427b84e62fc40848c0300fe2fac0628bfd000e00942e8822f1bc245747698bf4845f0424601807f045e2faa139c1091806178c03f8beb00c62fa400380f5004a00ac01880271f022fb406881ab01da2cf42ae8bff01221c52117c091021b15745ff41098062) (ReplayFast.packedGroup 6 0x1c3e88c85668b4b06a42d244858ad61212262c0f11c990dfe1bf84c48dff06a457b427b808209ea37cc0d91ff11b7e1c487d48d97037483146c583661c3a2f1c2490bc51af624b8b568d73114c71146af81e63cf2035c64d00d5052e357814a85ef0a7417b46838ae227c2340c1ef1f8119b606a8fd28cbb0b44777465b8076318a215c6af085518b62798e688c5705e470945e18c8e1782313c56b1f4108be0c7822e8c1b117c81846058c7a3d1a29ac6470a6917b607b8eba82cf0e0c0b342ed85da29422f1c2c51e0117861c38a7c8bbb18144dc45d987960f5427645d186fa0dda2e2c44d095916ce07190d48b4f016470d45a581ae2ea22d1c12d0262016c5ee45a1836240ba2bec2b322c5154e14590508827015c1e68487082514ae1d386d68a4318bc6ff45198876425a192c3cb1c9d053e2c783250bda2ccc0a744db8c8e43da262c0a70c9a36fa190c32114f9130e354908b1c52338a257c38f223512165ee8df31f4111de3268f9e88d3191c6f7446787d220a466f87b881930e1c0644457861604c20c0c11503010bf62d9903f05f910d63578520884f041c179442387fe4282210c60d0a5622ca205c57109cd0f965538d7487b7165c23b42fd85b60bf21dfc6831f4d0e861ad83db20850e5e17084c286ff18fc6df410d8c7a043219ac00f0d223e320ecc06503b10c9629488288643086c10f86471d4107ce2d28f2283e307cc0f8416b8a0e2ac2075c56f039e39541c481a5101e0dfc0758321094e02544fe8e0f0d361a6434e869f01fe05ac1d1832515ca3e9474b84a9172a153c1a08335166d0c86075869d0d961a7c407837f0ade39541c481a501fe157479d81331d2e007c5408fda81d7073c2b78e5501d605ac1d140eb901e0dfc0e7856f1caa0e2404a855b07421b5c35883970d2e0cb419082e113fa0f0433280eb1dae18f484c821b077e102c0f983e4881707c41f2c9c507af1b844e343bf84360f5c0f883be87af086c0f983bf8dce1b8c4e443a98d6e2bd21d0c6671f9a19a21cbc66f1edd0dfe79f80950ade3952175c69305da0bac82790a086c7163c351868086a70e1450043398bde36d219ac335067226721a8c05b194610521a7c3d71bc90cee00f8031025d0ce61f2833507c6264219bc3091d2d0cd64c583e4866720f445b811510f90ca607180b4864f04544964315893a161c279841f221e14f2174c79d0dfa107c05e80768597096c2d7807b213a0fba156c4990b0e15f213dc4471c223a0c09f427381f21c7a138c49908c9095e30f878706c509063208b0c846f0b8456e85a284630e1c3238cdc845f038c116c053016108ae2fd89b6844713242638dc684131a7c51c869683e72dec127825683e32dec12b824d04822e420f1c5a7001d076684b849f0df10746018801d043906ee320827907020ab20dbc63b1ebe01747a3415f87d236220a7c3e90b61053620490d6829716844f141458852422a0a1c099200500160028c4518560a2461e410986fa0eea077c0ef11ae22f429488ca81df03bc41588b281df14dc16540e58d363efa064c2d10771030e1c4837d02e901fe323864d095d01e61c582e7023e3eda035c56d00cf1a7c58f406387fa307a013c68b0d1a3822012cd67063a335a00cc9fb15d9005632082790c71003e2368f48801b0e0c34e8f628017039402a80b31b8239f2003c389077900160028d73051a3472002c28f05163452001c3851df90006001831500162fc4000806b1bb6456a001c00b17e200140078be900ce2cf4006800100d6034c003801517ea0ac415a800317e62fe45fe8c0503e2110c831801920461bea00cd0071fb615bc8a3400b800201ac06483a08007000415a8bf905622fcc15b8c0705662fc406180bf00d6034c0638067167a001c58a85df1b7a0cb419a897109e245ac8c486fa800301ac00280f10002019c035800b17fe2fb400c8bfd001e2fa459e802717e2000c37d87251c9201e42548063004a301a03ccef51f9613c42e491750fe9002e0078be900ce126c24c800a80072fb40138bf1001e2fa40338b3d002a01ac5fa800100322ff4069807500f211a40018bfb1b9e43042e484f120ba37ac3fa4027804e45840338b3d002a2fd403580d31fd2078c38186f7002a2fd4013800100322ff403580d31b7a301c0a68c04804f0004060800f17d201ac06980c700ce2cf418a802704622fc2013c31500322ff4060800f17d201ac0698067167a01fc5f780f101e62fb45fa8253004e39b40a28ff30dee07c4602875500d603cc5fa80f117da00645fe866d0942200c601917917f101fe035801917fa301400281e900ce2cf411b801517ea177c603866d1532300422588590952213200cc00f17d201ac033849f093a03c4005cc070032300a002c067167a00541048bf48003019c59e800b00022fc40028143064a2fdc12e807f17e900a6171837e800b03bc002400d81e201aa002c00b00022fc4002800f17d201ac0698067167a017c7298003007e39645f783151c5100160358007162a023c048808d17e62ffc5f581f106e2401c7ed894f0c82155c1d4914680030034005800f17d201ac069802917ea000437d87010e0604243a386f717da0b340d58ee48003003403580d300ce2cf403a80ef00020012084ce490e4a003c5f4806b00ce2cf400383ad03ba2fdc74c8f2d0211))))) (q (q (q (ReplayFast.packedGroup 6 0xb94091814d13c5251e6be8d9f1e06359a49bce8508c1246671e911291470a8c7ec474982aa3e0c3a4489f85b214b242cc6950d1e1ce42f2482b82e2202c2b286951585202e0b8856686ef0e2c415416d870200cc00e837702da2aaa3d3c6890f4d20165098c0d1712336a3dac9b721410bc64028df308c1051e17881468dd300d40198021043a202a34ec6430c9b1a6c705451b8d2a0b9c28d4125871a3d84189812513c517e60e781cb0a3914ee1078983114614ea2efd06111090e5e186830f03a2317219dc2e506750aa61cb82a88a5b045417c40e381c60aaa25cc4b909591316326875c8973039c155442b95660e8a214ca5d13310fe67f285e687330fe488e4345820204ba16ac40722390abe50b8f708457217437188588017002c1d4414b8c960aba0a2c0cb05a9006629685de8017002c37086e904562bc2005c6b10032052c40d82eb0d36165c3219055080a24c4005820f0ed5002e00c814b028a190c4988c6d0d3612a41c489bb073e076c00388070776002c553833720f9051600c814b0c86415420289310d6231b435b84a310360bac25489bb1f120e7c1cc8219068a18440a280ee8733190c65082d1070e308c32f85fb07320aaa1a2c64320aa12a47c48c6d0262101449886b10432184484583450852113c3da8ddd182e2bca14fc29f126d0e5e05582aa846f1a4c11b432d809e2adc2e343239306166c1cb4237928e1702119d09b0193206c26280c88297052c37085f9113d052e00c86b7215e24c402e85970d62190c40d814b04662be44e3869c846708cc857893100ba1ac4321869b103610441e78e050796422c48c8237065a0c8c0648946846742bc498805d0b2e1ac434d881b07f21ebc11980370202000c10c8331870e12243f2414ba15e24c402e85970c861a6c40d8a0702962be425c8a3482971a6c20883cf0a9e10ac198814a940f206c857893100ba0fe434d859713f9253e2538aaa8c6f00d4010821c8bf719c4254860b077917762ee894f0bba17ea0fcc1f90c6d26ee40d8aaa80331b8400c469d8d3a12ec34b40198dd200624d1c4a91555177e4d08531134504ae53e89ba824704ac09145d78b0607242b344358552294415543318bbe175c21a8331140d29f663984e887371b4433a4123824600da084c39b02110cf60fe8e8885db0bb419e4a67938e1a5a52dc0ff025d29663728a8494a3015410f481d8d3a330a2fdc5fb151d0e0e26d869d0ae60e0c40e45a38206168a4b6c1bf02a9257e0d580411a2d21d64b6820712bd20ce1148c92901f21d4419433b86760c42305c80f0c151dae407876a898f203c26345a7901e169a38dc80f0e35174640785d0898b203c26241f3901e07ca175c80f05d5088e40782228287203c0a14209901e082211bc80f046d29364078e62948b203c7f64a3f901e3b7a51ec80f1d8528e64078e4c946b203c52d4a29901e3e8a510c80f1ef528364078e6a91ef203c47b4a01901e3ada0b3c80f02cd27f64078abe93f7203c52c4397901e0e5a4f8c80f1e8514e6407853893c7203c51c49d5901e28824e3c80f146927164078b349383203c4fe42ef901e0bba1bbc80f06ed0b5e40782d69377203c70b49b9901e437a4dbc80f209d267640790569337203c75f4993901e40124c8c80f1e7d262e4078ed29307203c6e34037901e00da25fc80f097d21d608a887492fb19345864975871227524b8c3890aea29ca4a7c6070bde264a2fdc5fb132124b64078fad094e3cfa23dc27908f6005231fc63f06e23e3231fc63f08da003c31b859f0ccd242640784c71e1e00da482cf6b20b1240e369913891fb0fdc20548a3901e049451f488181fa054243fc4f7170121f61e283ea9057084c3258a42855f084c15748298c8a1d7240fc2d905f520767e680a6872719147d9422785be089c1c9831e901704bc1884295813a0a52404c243197914162828cf51706090c67e480396f205fc48b47f389f233020cfc19f1f3606723f7c0b900ed1f7e71f85a0825304a41c68ce10d2a0c3a033c64700cd1f5618c831719891d563aa8d528f9b094c5d047b59ee204147ef81c50f691f2e3e587cd15fa182454b47cd8bfa17cc54947cb932e26f42f889c08dcf34c41268bae87af1b9c1eb47a78d261a3c34a87390bd11e8e32484070ae242d21ffc3ff2239170e70a868b0b851e362b984ee8f171a2c34685451c111e2611c86118b3a07a42e0460b812a2c3a2ffc60b0bfe43a454886111375182e3058a9d16062712305c60b21d2180c4cb4787813a00023c1c4150822192467147718dc2240a3b7c4cf06290fbe267804907dd1dae34b84c78992131c01b452d8a5a14dc4d4408f811e02446bd449389263e2212cc25902811da61c0817384f23bea0a3c173028d0dbe0e3836f19111d8606584b28b6b163c10285b48ebb1a74784475986fa0dca3aac31b19a9147e260851e8ea7000464b828b19391d4641f811510fd1d366e180008e970a2c3f74749837e0eea395c43d0e551cf604782b10de51cde07984b28e5b1fa4451472b9e72010487f47298d7a3b0472042698eb209a238dc64b0e36308c82745e58d1e1a4c2f245b58be616d238fcd3d0d22313238dc71b0b7d0606591873d03011c6e7d182150b8d1c66506891d022a293238ac17d0d891c4606a9026857f22f4420811511010aee15f82bb1a5d) (q (ReplayFast.packedGroup 6 0x152c2ff8be31b1608441248e291acd000e014800306ee083c105400381d214cc18681d10a9617fc6cf8be3042209741268d8b1ace0ebc714901f067e000a108c3d710b5074607480290d3e0744184830104220a0e1078213041709f4302863d0b320e1434f820a842314cc2a585ff121e34146588faf02fe314c02a82f7042209d431c8f490c8202da13ac68b0b3e3cc454742119dea104c58241d1870a07441e080290c0a18f42cc83850d3e3ffc105cf2704ea3f120e8c20b061a03a429983850bfe2f8c68283c119ae06ac6cf838505ea39f47ff8c53007608440e889351c521db41268d6684230a1c1088f3302f605fc6778a5b1961082e2a580e986b62992015c38506b60f02014c3a90056082c83585e1070a0cec1899031010e0d6c188802901960b4c074854b0a663db41418c17158220b2105c38500560cec1d4830304160b8c6f4802920e20dbc13f420b860600ac1d483850416190c30d85c6841700ac1d0890f0752082c207864509123eca105c303075200ac770838506760e8429a82350b0a2e54141854b0a6617943378fb304160e4a2c2c3a900563b841c2833b060614d411a83b712f6190c521430380560e842a58533070a0cec77083a9046a0c0c1718de900520dbc2aa87fb01fe0ef45ca812f06e2014c1c9cac110890dbe2f0819b00cd0c0e1d4802b0742152c29983851dc20cec11a853512d225ec1de82830606103c1b7839286070ea401583a10a9614cc41383851dc20cec11a853512d225ec1de890f10362c146f286e900420c0c1d180cb015e16124bdc02b07420ea41c2896292d300ac1d483850c86171c55787e50d26166c18884891631258e299854b10b3243c370c69f0ce23d1437085e5960a10cc2f286e8904f0e1419d8ee1046a0e840f883ba8ff70eac13f87588f9b1f345dc8b8f0492346a3e6cd390f9a34321a2c05b06890eee888885a86df43e42448ac1164a0c441b78c1710590ed64b486e512c5082e1dd8eae8057013c015820b0a923f9c299838507520ed43fd8301069e1ba66f28433215e1ba23fdc05d13d6186e3f28eaf09122aca0e0c1c11d5d0ed610585491fce14cc1d483850d3e0ed432186450cde0e5c20787fa876b00ac078830d041615247f3853307520e1434f8fb31d5e07045598dff077212243388827042e42bc88e83b508660cfc1668b0512f6186c52748278a661a7c1cb87fb85c221644d9420b80560ea4168820b042203241ad8067104e03c475789e7095a06f41428a4b0ff5270e347839693672a3c48745859556071c182402b80560fe61ad88f08777123c559434f960a243a159c6710d3e179c1a783f91bca1a2c85086e880eb0acc03a402b80560e141e083bb061e39f41b7868f0d86152c2998305982e1612015c38507520c2402c906521360c140978033005637fc34f85491276270c7148a3b08620b4c35a89b294770ea41c28309060a419402c812f0056426c1cb89c31c5242bc35783f893870ea41c283bb073e27024d9c6c90a663d144128b050852186c51d482589123d721a7c671069e179a30dcf450ce2270c30d89b32092094441249c388fe12b24d9c61b19c926662e68bda932f26cc37289c28dc3122420742c193321b844cb42b985720b045d84a959a1230bc1468d2e94b311fc238494794b22a5218dc94717410b36166831b1b1e332218dc31b062e3342166cfd71a9d01d606e8249059a3aac03a4a0f941e334c665831d1a912a5e11a8ae080070d540014a938ece0a524f5c9eb08292a3e2198b04951309246c548ed8066008409743a9875223b24a3cd57087a356a3b6c9471b3d1d3e06e82b305921db4740874f1659251e66b8d670636251a186c38505ce0b8418646e7852e37fa001c3850d3e000a30dc61b1512093c547461b84c609343738d6d0c36358a548c03d00760002547cb93173d2a363728afe95132f7c5d7861b17cd0fde6d590a8829b138c1fb814c950f235c29788ca93ab0e1440d89d4862740c40278312950b101c2554a818c921d7252fd031009e2adc188869509d523be52f8a888d631f644774003800624d43588100912f0e5444b48ed95020d6c476835b0dd6235a540caf514cb15243644a618e6e2c9c1e04a5f8dca2a7a186c30d061e297602c8dd494a3366c6a685cf1b4128ee54d86e5150d28d61ad8d50942f12ec50b83cd0acd287633d84d48ba7165432c85d293c7191c04b8cf091eb192c34d908e904b2f145e4861b17551ec61098825071623d418683f5080a278a2d8c5910b621ec437a414d829a0c3a50bc4bb14bd284e02c90e2940f081435d412582521f9c1fd8124930b021c835903113091f2e11c801f01090486093812114511d463a888ba8a371a3c28d4161887a2f1a052c0a5155501e641280790e35041e0a98155020e0582140c0d50501053634a814c82db00ac0b645dd8bba1f2a2a9c0d50aa5280e7fd8a0285af0e6416b48e191c2298223dc38108f527ee0198a648733166c1cc4683897a1a0a270c19309c204c24e3c05f1ca50b2e01f82ca926b0b8470f4281808e0a0229ac3870a6917b601e85ec855b06bc15648f781be45ba475c6411875164e31e8a3a8a6323ac47b412593f604921efc3df0b2616c214fc29f0a6e14c449a42e79f1e054c1738fb09377369c5e7843d1b490e3674d805b082d0b961c68a1c829b) (ReplayFast.packedGroup 6 0xfd44e684a91ffa059c4d1899d0a7608622cfc42f0415145e0538aac801b23c434c85170c863ff43d680a7001a18140db84110006389228bc0030435143e28785171bcd144e289850d1bcd0a5e2cf86351ffe0a5c88a821a9013036439e461584a2110c30a449d8e4a1e6c27c849d16fa432223fc47f1411124e404883d10a608fc24984f716d9214e5c684f716d520f647f8253049232da404c83d09ee32e44048b6e90a3233437188c8909f13e45f048478b0e2302422cfa9172904a6094882e908721742bd8852908319247e1483d89263462418c40720dd14462b7830285db1a3417645019a8612746a4438d8a2214044e2838d126d1f9e34d87e685af308c01b821505ad038e07182a8905b15b44be4827815e007402a82d69007190c34d8f5a8f0f21bc4568131057e02d43c388408acf166407445558aaa1b542b34801857e04c43a947e980ba00da146c28d1add1f9e2ba8eec897f12fc4df440d8d5a1a6420684d907f6299a3dac9c90be62c1a3c5c78b11e1080e1028203139d1e2e35689768f130b847b047718dc623523a6c0010e9a0a3c64a476d909e0fa4428463d8c7a2114102885e8e5b18942ec47158dca2902374c30111a10bb6348869505d9049e25e85390812049c277430d861a2c1a31ec207108d05a62b781690c7918e601a8b3a88f711b400a847b0d2218e226ac3e909a9042620381088dc315ac50b46538692281a28dc2e10a35193e36a8902897b12f447e463f8f16200229dc0cd0a75076621d81d88c7b17944844639925a18fa165c4490595168e2b585a31f71186e81f90a48bff246c04e8a228bcb025404c85648bbb12dc65341218d22048467045858daa0ef2034c1cd00d1152e6438c9f04a62d9a29ac9fd01dd10161c4908e82cf10141fa81668a670e3c47a41bb91d6015c0dd44bf8dca26c2249c8ff173a08fc5db44158ada3bb21c5c641211d084e02a88a282970b4432380030716084c254814b0926171a209c23921ba436a1fccf8302aa06fc40343bb841e0eea1fbc63d0f11006600c89b5135a14a44d343d781e612b21ddca290f69048e1fd812287731d3463b43a9805e2c2c2518414872f449c3488b088727122c327437786ee26ea087c16f021d0dde1bb8bcb0886368a1bbc44908762f321b7c6c901dd053e44488871126223c442888d029e222a1aac35515a62b421aacadb0ca62b621a7c92914da02744f443459492236219fc56314b215a219dcd791b060a2c625431390721b9442143118a5e222a186c6e515dd0c0e2c1856286031b9447342f790ce1b9443842e59c560ef2001c3f900060b8e82088f08567091c1dd4283906209d61ca884284bb129c38b8cad1555082e5828dab17a20fda0e8cd8b19de35f46d48cb10e2a314a0a6c803183104a6114883c81932ddc5a0843d18260004064817b18c104963b88900823b03dc08e8a8a819331bc21e8c7080cf2e5411540038006019c1ad80c90a92074409440c99fce019e57a800300ce15341ad80c9024a24ea064c0c90006019c2a6854903820d6c1c287e705ca053425789ec838315cc2ba840e8193019c001854d06b604a42a440679fce23c2001c385000607041ad80670a9a297a033c1c106b6153400181c100ce0c247dc4067800607041aa82e304ba206c1ad83850d3e153406488290506082c15984e90fca3ecc0338123209a0f2c11a866f1e8a179c2ee827485c707041ad854d17ba000a159c56b00050a0e1c28829003e00d478b89d509ca1f92012cda9004a29d213acc531b1634b45f1828f228a211212ec1c106b62bd2108c251046a3592105c695097a048c18841d1870a1b0c364868f09c60c3a0e0c38500060704414881b15663abc4e041c1870a2982064c0c90e5904262058c1b097d03263f48a86816f1b8c562403f973a10e45cd402b805617342e78d9a8057350c2e58d4c805326645ce85cb174d000e0678029070a1a7c001866b1f9a00ac77083a121e6152c29980b70736197c11d85dd17c634b46b38d8b007e01d205bc00300560e841c2802921e63b84168833b046a258a015c029070a1a7c0018fcd005602dc1ad83b70a9614cc1cd865f0866388c244834e816f00ac1c280b703820ee205bc02b03a2000c0648029070a18ec7ff8671016d00ae01483850d3e000c7e6810900560f041cd83bd0a9614cc1aa83010cbe394421986b50416181458285dd109a2f8c5448d6684170174412410980520e1400182d102120d541ad83ab0ce238a4180869f1f9a0acc10590f113161ad41088217104a1812108c5330a961b842ee8a371149082e299854b1ffa383442c4109800619c400182d1005218ec1c2869f127602dc7ff82e3222a2aa40848e2905661ad42cc83450c0902de70686350d260e5a001c0b70a96000c299802921e617fc1c2833b1dc22a5c10840b78742000e00180b703a2252c52581bd1d5d07465548059025e03fc878839d1d5d02de00182e300521a7c4a5820b0612280c0e88ef5016e430430240b78a66152c2ff8faf1a0a32c40bf8c5300aa0bdc13a8f49002a02da0e8c02900060b8c4a5820b0a9614cc0e883850d3e2c1487c805d0ed227ac31e83bd160a17ac24484aa83a30eac0e887588417000c17183851552016409780ff06f20f040e8c0f30ddd03a63338634800700a414180e9000614cc0e883b706aa))) (q (q (ReplayFast.packedGroup 6 0x127c0798d33056e03b45cb80e7185e00ec04580d305d6178c4e342eb81e233e4166c1af035206ac6a4816b99d205ac65f42bf8a0e32fa07ac0f31a660adc0768b9701ce30bc01d808b01e233e406980c7166211341e58fe5085a13c415f90fd0a1613fc6a48cbf094206bc4e390d10f3e03d46f387e8857f3f9422683cb085a373c0798d33056e19440768b9701ce30bc01d808b01e233e459882bf1ece32fc166849b1a8a3cbc6f942cd835613c41e580d3018e271c868879f01ea144c3f442bf81da2e5c0788cf91a8e13c40798d33056e017c0738c2f0116034c6a48587094206bc3f042b38c2208d214fc1cd0b050a6e6438b670486324a13cc575071e03920b9c63508e1052e1688387194227c433480e702e501e60018079029509962db87bb1439095e407889c8497124c3e642238ada241480842098e9a0ee20eec01f1ea506ee66687d50ea904360ee8aaa801f16645058279021a003c0dd41f38b2e1aa471487ae83db415487e84c2830717dc163822904ca060a0f3c39504ad074631d837d04f20b4432e8769086a3dd402a8e030aae07ca0b7c16f1505067e163816882df1b9453f41698402303a0a6c4f309f2335a0a4c0f71ccd051e5488076826b04943aa812b849e098c5cc4125977e34fc1288d92821f2254372888a821724f44fa809d1549040e2ff89d6804b190c310860521e601741e6819f0b3202640958caf095205bc0858147004a28fc0b4810f020603fc6b082b31c1a19c43f68edc821f1a3417589a30292043a012c10b0c861884302812b21e6067c254816f028e1ab4346805d0d3602641e6859913fa32bc22c845b006207a40f5820f041a3834555867102ca04d40a68125037a03bc3c3800b00490496321862121e6083c3028599025632bc018819f095205bc08581470d1a02640f58aab02ca04d47068671041a1ab402e869b079a27f422c8125003238b40e8875300160afa092c0990c8618840cf812b0c0a43cc254816f0216017434d83cd0b3227f40a386ad0d1a07ac555816508b607a47068671195e083c0188135024a116460c891702fa079c0e88ced049633aa0f3c6430c4218142cc8caf21e6017434d8099079a14d2092d0f3041e18142cc8caf006204d40f58e0d0ce208340f484a908b2116c2268619024a0c141f281e7053e13cc4a141e78b3232bc28b414d8d5a1e2c19581c5037e27741238124828f1814879805d0d3602641e6859913fa0bac2548caf08b238540f386970ed613242af81e903d608348658e0d155619c40df8e9701de06740e88c1700162004486410b8c861884302812b08b211340cf814d120e026432186210b3243cc30283cd00ba05340f3810b0c0a43cc02e8599028d079e1118208828f079c177814683cf1a6c4b38696828f07b4213410b8256190c310860508b2053470a90f3033e12a40b78599195e116c02e83cd01321a6c14d81e7147e131c3b581470412042c2b182b30c8643cc36a8e0d0ce20aac4c742b39a763ffc33a41e7a1e6147c0f481eb041e383433880ef06ba0b340f3429b879a166404c869b0202260c74b416f80ba2634055820d02d1053609584a90c8618842cc8caf0c0a116422d844d21e601740cf861901321a34714816f006207ac107820d1c1a2aac059867102ca04d414d81bd02e2053419d8ade85371a340b280990ac6358436a829b0a3a2b7c48b833b060a30641f282b309e613e40e88b7504c2331a159c5df112e290214dcecd077905be22690d30d1a12a422c805d013228fc0b4816f0ac6358414d8ecd0b0a19c455e429b8a3a2c0435a87ed0d9105be0b789a28257190c310860521e601741e6819f0b3202647e284bb0ad6380414d81e9025638a434d840d13fa153214dc6430c4243cc0cf86050b323f1414d869b0976380408586ad11e10a6e32186210c0a0f3434d859921e63f1425d819f1c02042c21690d3095a03cc076856b05663f7c35a87d106f60a6c18343e5945e245c6bf8be51ad21d7c6c6429b8d7e0a6a1bdc37b0d7e091c421885486f738042b584bb060f04ac1078e011f72062c2d14305860a0c1c5ec824b17390c1e13082491abd0c166c38bb704a234da159c69b0c8618842cc860521e63f1425d819f1c02042c35584ad01e603b4159800306b90a6e50781e7848e2122085c6971bce042c51f419f833e0db4478419f833e02644d1419f8c0a1574879805d0aa20f342cc86190ab20264335869b0b56032c0e185810b8a2acc21b845b08b232bc14d91250cbe34ec3f28f9b07ca43740cf86b71c2a1b24347830706f60e240a681e708ae30420a6c2830262053442e8849072a212a141c283105d079e19d8305169e31246188c3f186e312c2e7861503ce448c2be433b94660cec13082511a690cee5da824b17310c161828bcd176a2f3c5cc8bad0b9e1d2a182c7ff0c2e0cea0cfc05d0d6a379c51f8101033e03bc18243e5995e032c321869b05d61a5c3568807000e3ecc1f280ef0a2f0744005878685371814879805d0b32190c34d86711e8a18d414d8dfd165643c410c40e3900e0e1c0714419a142166c2cc8470834b019404884970de506860d281a101fe3e92101c9f30832289a0b3c05d00ae2c4a0b1c20310e9003600684a3001a059c871805900aa3ff404b8517033a058c4d1451783b6268a0b3c00d03d6025c28b860500ba) (ReplayFast.packedGroup 6 0x1684674832302ee06140c48cf9185e011c06b90b886470d0421b84551a8639043d08deb0b4233a407a8a5a826732fc6a2807d1a820d0421b80f5172e010409982e10df61c942d08a5b19d10b865cb807b0cda091c0f88e7d185d04ce03e8d4100820d0421b8177050230bc0c7818919f233a43ef813e80fb0d0421b80f500b6116422d844d1a8e2e5c6a1807d197e13dc0998d450582390461787a121f237ac153c189060d04ce5cb8d431a8e32fc27b82a701460f3420b84b1004a1b2419785f901dd01f640d805b01ea028c03e847d079a12c420b8717004901f607a80fd00b604bc6a2834108b62e5c59880f510360b8467c80db01fa11646a3844d00b610dc099807d01de36cc7c7407d9a862e5c278851b058239047b08c2f0f4a4524382824700f90b8607e805b037e37547218bd302661acc170878906463a6c1c685a6877329a44da437d8f361c9420f801302810d0607a893b06810dee7538d4a86830d0407a854e8683351c07a834118be351c07a8420854f123423e8c2f06f6351214fc4f11bc909662d08cbe845f17bc46b40fb9cb62e5a07ac0fb1a8e03d405184ad0a8a23c207dc0fb0a4e2f7207dc0f50146138c26e85c51a8e350c153843708b610046a5822f0d920a7c19780fb1a92380430581c519f2374442340fb834e2e5c2ae8ce9038607342c08cf9197e036c07d88c31196181c12c432f90360c560518aaa853f13c427b84f3053e32fa117c2a71a96116c5cb843701ea028c2e28d4309c6351c27284dd00b6132c6a2822f1a9212c418a84f10bad0c565988e4106f61e9461787051f361b2c7a28d32845f0f24279831506f633e41178c2e861b443c29f42a781ea028c256410194d20c3207ac0a3166203d46a384bd054e350c5ee83fd00b6137424584071b9e10b43ae8ef7070e3c540418b971a9607c408042a781ea2f741538cf901ea351c265848d08fa30bc6a283c9065e372c5cb844106f60c54278829f853e35221bdc44105810cbe23e8d4501ea351c2398cbf065e10fc6a5432f89ee1ca2183c5a119d10a9e07a8bdd09160a9c3ae42ef888213dc160d10b0cd90a9e0518d6b037a070c70040f588e6132c051860d09c62e5c6a0804101ea0b046a1904b10fa1e64382866d00ee30bc06e82a71a650b062298b27105206446b58dd3037a380207acd410c1a2e5c67c82b701e9040622582c081eb036c07a804100ee1bec37e87250f2a21f41f58d430786004c6f284f10a161fd465f40f5808210dc22980771a861bf43ca887c81e3117c043c0a3010d034e37f8ce8817f2adc6a040a381e6039c0768d33185e2e5c05185e30e21028e07a8d4d01da2e5c0788cf901ce30bc06980c71662028c21b80bf01d6351c1838c8b06560bbc2718dcf07963f9402d85db0baa1e0c27f810086572e5c6a182f18886352a177cd41056f11246a540eb8896352a05fc1af03560b346a48cbf1a8e111c22082f11a81028e37e87090df61d6c07a8d4d01da2e5c0738c2f007603c467c80f31a66034c59882b7017e06bc0d681a90356352469f8ce9197e03ac7b88e75020a15741af8d2f014635147f584751a120bbc6a042f19c32350a15bc7010e8e03c467c80e7185e034c15b82c98592322a15bc2b70dfa1c2407a8d4d01da2e5c0738c2f01e233e40798d3301a60cbc1bd837d08e60cac37e87091d022e5c02f82f10c5e34bc39e85530a0205ec175432b81e603b4195437d8fe20114143828b1a121484697437b81da03cc19583d30e061bdc07a8d4d01da039c61780f31a6612941238d3b0df234ba197c6fd0e1203b45cb80e7185e03cc6998d4506f6350c197844d048e350423a8f7907da0114143828b0b5634245098d2e86f70adc6a386fb0f36032c72084f109e6160c6a4432f81da2e5c0798d330bc6213215bc0d301e6039c61780f119f203b4166830719160adc229832b848e2132183c7010e8e0b260bf81d4856f350c380874701ea35340768b9700be03c467c80e7185e03cc69980d301960adc24b850105923512175c55d19d10b262ae8eb119d10ade37d879b1d02022c47b88091a7e34bc15b84f122fe352424e8881197d0ade20f8f391c820f0c6a08d4508fa34ea07ac0ed172e039c617803b01a603d4164904b00ee0b246a1849f060e35240798d33056e03b45cb805f01ce30bc04580f119f2034c37d82eb0f9e06a467442c98592351c1838d490a0644d2183c0f51a8203cc69980ed172e017c0738c2f01e233e425081af0ec63a047bf8d4a859303d46a080f31a660adc0768b9700be039c617803b011603c467c80d3088e04fc37d82c91a9212840d787ce8593034c07980ed01ce30bc0788cf901ea35045cb803b088e04fc16486fd0e1234cc1758ce902f60a042a9809f04e635146978287191637fc02c86310c5216fc87142eb8dfa1c2437d80f51a8203cc69982b701da2e5c02f80e7185e00ec04580f119f2034c18388f70f9e34fc0d58cbf020a028c23a82ea8147028c050828b02ee401c697430789360bae2ae8d44820304042d342c98e061bdc69982b7059103d60798d33056e03b45cb805f01ce30bc01d808b01e233e40698b3101ea350c24f82eb1a8e110409f86fb0e0623dc3e786f71a7e06bc0d481ab1a9233a465f82ef05933424147879f05910bbe08280c71e962ac4359832f0a1e2912175c0f51a86)) (q (ReplayFast.packedGroup 6 0xc946a1806d0786004c8618d0e84db35342dd8e0d1be635141368d43089a0f2c48a8dce84db0f24036426b8ce240620a4cd3303fa0034645826b1316352413e811905221d943bb86bb029209b213ec00d191603dc136ccbf038a28f212cc28700ba00341458d2f1d3e07ac554827c845b0f341504047813219b42ae804719d108762278ef483df003464584f10a1627e465f41d581462cc4243898d070e3e241c58df283371164278800d191606640c890e10a16352465f81b9151637ac380866d08ba2e5a0ccc47d01f6388c67c41938056352a044c0a30111064621b80a308fa12b20c4c00d1916028c0dc8a8b0e4e182c384907f19f1011e0068c8b02fa03e437d86fd0e621c24023815c811b00346458ce902fa2e5c06a803d00be03e404680a31a8209cc6a38eb51a86412c1e287ff0cda1bec37e87310dda1c240f0804702b60d7c136827d1a5d011e0068c8b02fa028c0d98d3f133a264c023417b801a322c0bf80d7197e06ac0bd84731dfe41fa0bdccbf02f61c840068c8b01ee05fc6e58d411e1a06246a3417b801a322c051870b02f5062e0068c8b01462d0c393870902f741fc23984751e423502050c00d1916120c09b8c2f0e161c3472f874702f633a4050901d1b9232fc2788b4282f7035c0068c8b02fe06a40ea40a18aba350c0068c8b014635240d780a11516064a07dc0a301f605ec5cb40fb8316350c0068c8b014601bc0c886fb0e021e6c3a380fb02ee05fc61790f90aba412c6a4849d032732fc0e28a4c81f7028c0628d410962352c28c8d4d0ce20b3407d40c5814603120c8c0db001a322c01e8d4305e201da0c5c00d191633a407c81790352062c3a1873302b9062e0c48b9701b600346458ce9035239fa0c4c0a302f7117c256417381ea350209bc00d191611cc241812fa0fe30ba07ec0a3149903ee0688d3281eb0f34028845b218903be0d4800d191603e465f80ef172e036c2f6873502b903be0068cbf191603e46e58d411e1a1c743928c650b42350c2788dc881a3037c0ea40bd8c5a259478640a189e213e45588cbe813b11146a5407d826204bc02c8de880a7010409f404d9b962e5a023cd2f0aa634ca022cdcb1a8100360518b31068210dc03e8d41009a01140bb800d08e6120c617804700322e5c30684550fd6351c6a18cbf09ee014c050870b1cbe1684674818b08fd014e1a08437008a05dc0068473009a120c617807d1a82011c00c8b9708aa350c3068d4701461fac65f84f7017a035c83d8cf90f4206146f58306803319b406a8f4c801b013405184b100a630bc022807d1a820d0407a8b31001a33e40c281930322027474780a309621b246a38b311e8a33a421b8b9708c2091c33680190df613c409b85150e4a096204ecf450c1a106412380fc801b352c02680a30962014c617804502ee01f46a08341086e02746a183c501a2351c3068b970cda1ffc37d82870f363f846a686711a660a3c1458d09001a34ba068c07d1a820d0402680450146014c04e8d4302ee149c23086c90fd632fc27b81ab01a214742ae8ce90b421c9c399902081a303d4077409d985e05dc21b845308aa351c5cb866d04f61c046a487470aba33a42c585a480a70664022c04d01460114241822c808b028c07d8341185e01f46a0805301a20114068801d00620d0421b807d1a82013407a80a302e612c404e8473090234cc3f8828b050e34bc10e8605069505ce251841901fb1db442b40d181fe33a41a084370cda1bec39280fd197e168427880331a961e6c037804d00fa350412381f1013a128c20c86710ce611c46a682970a323e746a1409d81fe33a41a084370cda1bf438480d500fa350402380a3096211cc3f880a1050e05ec0a281df19f1014e03780f500a631740f84053985e013403e8d41068210dc07a80a3008a01646ba830b00a616ac04e87f1050e18dc871821d1a5e07bc1458d3301a204ce25190a30ce205ca068c0a3166211fc258409d88e60fa425888f9013a08cc4b040539a9610dc33686fd0f2a03546a080470132028c0298473096219ac20c8ef10c2d014e21b909f07e20f0c1e289831a8626c42298d470a5214dc4d58d91137901166a58437185e19b437e8709014634242d7805308e6128c3f88045050e2a5469981451335014e2588a690cd6185a026c07d1a820d0421b80f50146351402680fd0fd62e5c6a580d1025e014c02c82a7185d034603e8d41014601343f58b97008235141a0843702ee0344617866d01aa11d47a640d1809a03446a380fd1d46066c0c4856481a3034461780f5009a04cc0688c2f0333014c7f8819b16620662099c0531ba903466a580a301ea01343f5807d06822e5c6a08d45078e10dc14080d508ea05dc84f85af14ba3422026ccbf1a8a01f46a08341086e352c0688d470266014c0268059185e2e5c153cd0903e216bc1f640d180fa35041a084370c1a114c5cb8d43092e03441608e410e5630bc3d0824703e237ac1538e7c81a30d042298d430c1a2e5c030807d1a8210dc27884f91a9203440bb895f0647441c67c40d18682114c6a1849700fa35043068b970082352c1e38091086e028c17086fb0f361e447ea85c9005645fc69f8dd319f223dc69986630ce2186406884b0826704cc278852701ea0dba099ccbf1a8a01f46a08341086e04cc22a8d431c821e743d087091bd6) (ReplayFast.packedGroup 6 0x171c2778a7880a7005c6a283c7001a322c267804907de0fac2d7847304263422008c0171a8a02440d682c300a22e5c1e3800d1916133c02486f30e263e4439087971cf61d041f5847308ea30bc0258f7301c205dc14380d11e1a34cc0089009027234ba028c05f088e036c7188052802700ac6a38d49002e35140068c8b0146004c6a08049099e0f1c04d8b97088e014c37e879507d611d40288c2e81370034645802b1a8e004c6a084cf1a92005c6a280a318862644617809508ea3054044c0f919d1004e026802b1a8e03ac06d800d191600f46a481cf0146266c09f86fd0e120224617817f013e2a540098d4a8113028c028c0931321011e21b906a8057011c6a4802b1a86014405a8d4080a33524023802b1a8611741788b96808f3524023800d1916028c0288089172e00f406d80770dfa1c242568473091a04ba044c051008e0222028c04700a2026606b80db185e01a68358b9680a3005c6a2802b1a86125c1e4804701321d0c0068c8b0146026c02880931556072473f8ce880a3028c028800d1916350402480171a8a00ac6a184970792011c04c86fd00ee2e5c034817b185d026e0d481ab02d502663d480171a8a028c046c4ad08e61192028c02b1a86005c6a2800d00a2322a023c459008d014627885071c82023465f4047886e003464580a31a82117c5cb881b155607240e68ce9197e05e44af402b801a028c00cc50308a612b46f28fdd0ada17646a88546802f005c00c8453016243846a4401980a230bc0238cf9001a322c0bf802b1a82012400b80fb08e602845cb904b003101462418050811b37b45a14051808e33e400b80fb07a62ef422982211f95011e00b8047185e120c71184370d72350c0158d410132003464580a3028628047668d490a0233a465f84f901f201448644047802e3d94023809b0056350400b8b9701aa02342818d4903de37ac380837a811b2e5c278802b1a82005c0068c8b1a86412c0a386fb0f361c9479c80c10a022a2c15f40478056005c7b28047086e3bd48254047801a005c0158c8b008e33a40be8f65172e3504024809900321ffc23982870119011e0158d41001a322c0238cbf01ee15746a480b11a86140486484f90e5e1e9479c80b58876352a058c137002d021e86484f900a31cbc3d28f38808f0414822402b802e0754617819b043a11640cc4017801a005c617802b0096021c0238d41090e11441164047816205dc0288ce9008e35240da800d191603e46a38f0d1e3e1c72058c017185e00ac02580a30161021e00b8c2f0056012c05180870163120c0584087808e35246a38d4300560034645805119d203e40bb80bd02e500ae0238d49002e30bc6a3846301462cc45cb802b01ba036c6998cf90906097c6a18441010e065c0ca808b9e8a12c2043c4f3001a322c87c8a691a82133c186862c808f005c6178483008d020e1038a04808f0034645805119d203e400b8c2f1a8e028c0418d41008e02d40708177172e3c34139871d01723c7a023c00d1916020c6a0805119d2005c6178d470146011c0258b97088e1bfc0a18cf8808f020c6a08559001a322c0288ce901f2005c6178d4701462cc405881771e1a1c74398804719f2065c04389fb1eaa05740d881b3197e34fc7958eea808f351c028804719d1021e1c78b311435020e00b8c2f01462cc44c6855115ae3e241c78a1a80a3005c617846301462cc4241855d1a92155c02881771ee602c48768b970056008406e80db08e234cc67c86411eb501462af8017185e15746a484831a8e03f40b281bd1ee643e467c8b9704f6350200bc01719f2075c6a482eb002e33e40eb8d49001a322c0bf8d47008f03bc0e680fc802f118c00b826b1a922e5c6a382eb01aa0034645817d04e6011c0c88d40802f005c00ec455010d005e00681731a86351c045801d197e10e400b401d9a8e003464580a3037e020c00e805102a235047da91408117351c0068c8b086e03d46a084cf002e32fc6ef86c90f1a23a200bcd43078a003464584cf00ca010c04580a301ee13dc1368d49038609f483d90ef01822a2c08e801713361c9c39782dd1a5e1e543e281e507de0ce429f427d899e43ec3d0426d9d2a37b431641d788c609ac0068c8b0086351c05180d7035e05fc2c38f3503ae11cc07a87451a8239cc3168d4308aa12b2135cb9701aa00aa12fcd47001a322c0518483177a3ee412f844d08aa35046a58605172e133c06e8d33042634245a585af1349097e24184ac844344242168b84826f15dc05184531dea07bc39387090442280467c8137095908861e98453085a3f2c77a80a320263ad409b8cf9170a2c9a015c02b1a89034e0068c8b037e07140698cf8805715dc6a3800d19162e5c01e80a3044212b421b80770df61e6c3928e95197e09ac6f985c51a8614046a584f3065e10940d381cb0056097c69f862f057509ae6a3800d191635042678fb904d633e42c388b284d7026412cc0a31d9908860068c8b007a028c239848308fa30bc6a08447003205fc0be8cf90c1633a20adc4470293133c44e406da21601da009c04d001a322c02180190cda1ffc23986fb0dfa0a1c3cd87250e6238ec12c8d33002633a407c90ad0232132c17a8681044209ac2de800d191603e4051826d1ffe1b9c1af8633149a069c0ad40139a66017440d800d191605241358d4d04da)))) (q (q (ReplayFast.packedGroup 6 0x12640518b31006607bc046872680d30f1c23a907f0e0e1192019cde507aa00840198053095a123c36b818d22323e7c0574053892201fc7e34051808a005c6a28009093206bc048806501321c4a026c047002e35140088d41078e00240068c8b19d218ac39d87ab04e211d41f18c2f0dfe01a2023c00d191600446a08049009a33a407c8179008e046a026c0111a82005c6a2800d1916014c0e28ab3197e03dc04d8c2f009a01842398045002e35140088d41078e002424c81af01221c4c3d48464809b036c0344013802e351404880111a82002424c81af008a351c0288b97001a322c2678587013a1f040098437009a14f2009cd47001a322c00b8d45001200446a0806d19d2024424c81af008a01445cb83c70146004c05082ad0f9202363d4808c814315dc00b8b3109e213cc7ef8d431bca10cc1ea8821055d027600b8d45012200446a08009093206bc0228051172e0f1c05187910f8e11941568473009a12b2036c0f902f23c34023d0bb0c55011600480a3008e13c40228b97009a018c62c8d4280c70024279805f81e2351a026c45508be350c2798d46808b02ec0068c8b0022350402480171a8a002424c804500be10dc03b86fb00c601346a14063886e003464580a308a6351c74a881b197e034c555405f8022350415b801100de027402384f1001a350400480a300be350c6f284ad0d06152202fc00d1916012405d80770df6005c6a28499083601367bb849d0b9232fc0268d33032619c433340478176003464580111a82012400b8d45008e32fc02f8b9700c602740508d43209601b2050c50b056e05ba04ecb971a8200246a38587088e2282031c00d191600446a08049002e35140048499086e01dc37d87010f361f0c79c8d4308a6351c2c38ff480bf005c6a280111a820f1c004800d1916017c21b845508be350c3b78d4680bf011c65f800d1916017c07c8ce9038a014a02fc047197e0134699805f1a5e0af43578d4c80bf011c65f804d1a6600446a08009002e35140068c8b012e1abc6a682c31a7e072c3fb8d4300be02f46a390e5185e11d46a5907f1f0e146202fc00d191605dc0bf8e57185d013605182b5056234fc69780970e2d011e00b8d45002235040068c8b00122d0c0228b97031630bc835800d191603dc00b8d45093210dc22a80871a8501166f58701017600441bd8d40802300240068c8b0022011421b804d197e03dc0238b430e4e38ec02f80bb1d22351c6e58b97007a046c265893b0a9d017e004804d197e011c0068c8b01ee011421b80171a8a12640d780911cba434406d8d33225e2e5a023c4f109f2011a026c0451b962e5c0268d4a80a7025418a404d8896110c6a38d430a163f92023cfe51a8501160238ce9012a01140e28314808b00240068c8b197e372c5cb803d01b601dc37d8725093a0112023c00d19161bfc02640459686350c015c4f11fc900460068c8b02ee05fc87c8c2e8013005c6a2800d191635240158009092e350c0088045172e00f409f86fb0e4a011c6a0844d1ece0f2c65f829f1685011e6a4802b002e35140088d47001a322c0228b97007a04fc37e87950146133c1e383eb08ea30bc37f809300a501166a4802b002e351400484971a8600446a3800d191611546e58d41099e004c0e685151e523794363803320ea352c53d800b02ad004e0068c8b1a8e133c00b8d45197e03dc835809b185d00466a380eb172e372c04e8d40801300ac6a3800901d62e5c022802b1a8e0274004c0131a7e06b40158d471a92005c6a28091001a322c0518009172e00f406d813f00be1c0415a82bb0e8e34cc4cd8011039230bc674829902f209cc50f8d40801300246a680131a7e00ac6a38d49002e35140068c8b0146018c0508047056a0aec699899b1bf207246848ce901f205e46e58d4b1a8216bc1e38f0d07de1e6439140a1805635240328d4300c232fc28a8d47001a322c70c84551bca350483a84cf1045018e6a4802b1a8e074c0068c8b01ae037c6178d330126012c51e86711e0a07246a58edb1b9634242e3906b1a8240642d78063099e22d2023cd49001235340098d3f035a00ac6a380171a8a02440068c8b01461f3c3a08011185e024c023817900a733a40e48aaa808f06b400b8d4501221f3c3a08011185e1bcc3cb80d11a661abc22d8d4b00a63502008c1ad001a0b22004c0131a7e06b400b8d450122003464582c3001235040088c2f0086035c023804d00bf017c0504047801a322c0088c2f02fe035c0048d41002634fc16181ad0056351c6a480171a8a024421b8047172e017c22086f31a8617b47b38cbe808f10dc00480be802300246a0802b1a8e00440588047172d02c605184411a8612342e24011802634fc16181ad002e3514048800d191600445cb805f007a036c050ce31027d00460048d41014612347904009802634fc16181ad0056351c00b8d450122003464583dd099e01445cb8011001201946a1809b185e011c05084731ee61e3422a88228143005c6a283c7001a322c02483eb0f26027e3c88464813711d460a4011802e3514048802b1a8e004c69f81ad058601445cb800d191600440238c2f01ae11d488287128023005c6a280910056351c0098d3f035a0b0c0288b97001a322c26783dd0022035c06f8c2f1a66012c7828d4b00a61e4c3cd85191a861154291897f1a12) (q (ReplayFast.packedGroup 6 0x1c6c05e840108b208cc1c3814b0e2e0e8c0e3835d1c2a2c047a78130817b328405dc6050cd102e611982d11f0a0e1c325869b04f2129c1cc8a8105ae0cc41ae8131161a1814850848f0d221a4c34582ab04ba05b40fb40b59f0a2acc711880702960e8a015c2330c9642bc2cb835d09863f948948973005502c63549055007a00cc70a40af92620e640f94049840e164416d826f1d120d9c0d187790ee601243b387e30f0a0a4c56a861f0c463c7406c817d08ea0b0c24d81b31ced005616d82071d121de43b987e30f0a40dc36d8ab8801f005400740ab840209a43d940a38c0608142dc903f05f502865668b8a813f07cc671409d870e0b4425c403b80760104627409b870e286a04cc6030b71025e0228882812b25b47c183bc81231c6417f408d84ae0ccc20e88768113095c60c408795421702040ca930f7101ee1228b4680ef30ac61a824316a501b61ce909280d7032c0e1860b0afd01a634d83da8017002c00440238ada191433c802280cb272c4b5895b040e2602011c56d0c8a019403d806b00da008c2ae806920bd01ae03280770ada0204253817100d626442b240778c8a15b403b40818ada191450a80810d120da436b40138c7a004a040c065094e01fe4f8875880f715b41cb833502e2253a03bc01b20560ea2035c17112ae202a034c6cf0d120de2032c56d0c8a01a4236806b00c901b634f909480d70dac2ae86d70d3e008a032c06500d211b42b6864508d601ac13f801f012e129c4c885d080d70cfc0118687212901a6322856d20be1a1c2b6880b00d10196032856d07021f9403589e31056253a032c065070219142b6855d0dae0e043448ac306f201a6253899a80cb15b42f280650ada0e043228a250ac1019623d806b0045018e37a85ad09a1017e7c78967020d01561a3878b11b221546a886c30d92000c1c283a113c2104c468868f0d16149c2a2891911820c3c4598247022212dc16284d30f721f5c3b3877100b207f40018855102608cc4338757119e0ffc1dd88a7023e0a5441c405385aa101c60d812080a31e2c08740378dca225200ac599002a083410a8df108de00da026c23b048d012e36186c90d161aac21182d50a9101163728878807b415467184c300ba3c62019c44f098500ae67184c300ba0f2c1988410803b182487340198cc23682008c5950cb2004200bc0250b25004e434887b0402215a008c26f05be079a006cf070cb5002e7688a508013004c0058009089a3502004c0191a8e004c21b800d191600445cb803d001233e400b8d4516620f1c2678d4b0596342400e86fd0cda0b8461780551fe23aa200ec00d191600646a384cf00222e5c00b8d45078e004c01e84371a960b2c684800919f2028c3ca8e3b07d611cc23a8c2f015605dc0c380891e19006600984530015004e0088b970026350415b801d1a9200640068c8b00222e5c01e800b001233e4598803303de37ac380866d185e1ae4248802a806700640098d41001a322c6a38fb50291007600c80131a8200445cb800b001a322c281850d1a8e13ac0ad40198016002467c800d014637941ea8033003a35240e18019008a077a019c0131a82004415b8b96803b002c6f28021001a322c0088b97007a002467c80a3166200743368c2f00a600ae75482e0803b005c6a28499003a004c6a083c7013e1bea00ec0a31951004e005802b00222e5c005800919f2003464580a31a963f940098cbf1e3630bc00e844b1a8e006435c8d4908e606e40f781890e4e33a43999072803b003464580f700222e5c33686fb0e4a05042d0899f037200ca009c81b0012096467c4011803a002e0048cf9002e35140068c8b1a86125c0088013009605dc0268dcb1a823d946a3878d099e41ec458879d1a96317c71d88bd1e1a002c8a8404d9a862e5c178800d191600f402581770026005c6a28d43079201940048cf901222cc41608e4105d230bc3d28e3b030e1c14674807b14ae03e406e86f1023234cc0ff8ea91a120154782404b801233e400881bf0146077a009c00919f200440df80a30026077a022cd47001a27fc210401389e2002467c8011037e2cc40aa8ab105da1442008cd43197e004c00884f700bd00466a18011008a1c9c00b8d450f521af2023c371050901166a18cbf001a322c07b90c90b42267c019cd4919d234fc05180951321004e65f8d43002e35140068c8b172e00f4009832b00663902009ccbf1a8613c427c8d4900120c8a008c00d191632fc07b80171a8a350c24b800919f211cc0088d4108ea30bc0098b972096021c6a481c3008a13c42c1404580923ce4019c7a10f4a37ac38287ef1515004e0068c8b01ee005c6a28497001233e40258f730b6602040bb8ce91a8e06c421c84f71e1a0df438e4011997e11cc6a180a3002230bc0098f21172d004e00b8d45018a0bbc6a34011997e11cc00b8d451a86125c0048cf9001a322c59890f9143e061c0cb8ce9036200446998dcb172e00f406e80131a8e116425584af11e1004e22084f700ee0df437d4011a1f2015c7828ea8801300240d780171a8a003464580111a8201240228013006610dc22f8453172e350c06d80771d020692019c04d008e004c02280171a8a00446a083c7001a322c0248009093206bc0348c2f0066350c04c81a500a239cc74087a908ca0f8c03b8e4100c62e5a019c0171a8a) (ReplayFast.packedGroup 6 0x5456f84e714fa13a4312812d03ba1b841208aa700f613a42788ef70ffa08e412591351cb501ee120869907623f340a2830280ef156c53e8dc509d101ce105913680e317dc6b640618262205c1998b651aba324202fc87f16d1013e03b804f168a0944612404f84b601ea020c3430b8500761228f94802b1b241ad80970d920d6c416804f002a021410d4015809e3bdc416801500820074420805f09463874364823b07560d6c01f8adf002613c41a3814502aa01846418d211a1a32ec18e887280c7034c445405f809e210477b882d002a010400e84a31c3a1b241ad803f15be004c1a3805f00c30184439813680c3034c35d85290ef222d443183e1116d017e56f86c906b601841009131193a0954658404f905a0054020801d15be00fc27886c906b63874210804f00be3bdc0318c8310e60ccc12b841d045234a407e8d0c80c708048988c9d04a608fc5b187cb191d01866418d1b22620b1c3a8405f803a010400a882d009e00fc2788421225a2b7c70e8e150d161aa411d8ae1226e18242fe8737155e236a027c6c906b61a64712821b009e3bdc324805f1ea244dc244859e80bf00fc27886c906b6389477b84311c3a43740278adf060a023460c40498152385200ac82d003a040c2ba8e1d0d9200fc278838900be1a641bf897100822b7c1ad834700c2004c05c82db1d121dcc3bd87850f76440403884b7002a219c430886910d614a43538063208d005605c86851d121dcc3c291010efa0b6c1b180730092005440a40739dee238a038c8b510c622e4406804880c3086c27880711906320462a84f5190a1ff41ea83d30bad010600e86c906b604c401f89750082254c2948aca80831b241ad801d0c9e04c42ba807300c210dc081869906fe044456f803f068e01044be807080e704c47228e8f0341010634c86c906b6010409885750c9e3c4c4be897512e20e4c09c4071840208141ec895d1bea27ca030c01d0d920d6c09881030d3201042ba803f09e210841a8903112fa004c5c78d2502721124696404182623a5c6838aa6803b1b241ad801d00820774030810900b21c7a030c6c9003a01043fc813f0d920d6c0ee87d30d9215c4095803f09e238747c78adf0d32102c030848b1ea2092c77b823880c33bdc4ca40418ae242da00ecfb9007e0e243f38971027e2b7c04c8041226e14bc467801d11a5010604c82d902223874364869906fe206c06881e10ae200fc278838900be1f9c4b8813f02562b7c1ad8347098a25d410d804100260b643538cbb171e03ec030813d02761de43b980b90fae1dfc113807111be21a40cf88dc80e31e1488087bf00e201cc30483df0b620bf42dc8e4711a619ec21e857909f50106364835b0436044456f834711de251c0b180410145026608883890fce25c43648571027e04ac56f803f06b60d1c70e8141098a25d410d89cb05fe1de43eb814311de251c0208098828722344488609207105061889136827f1f4c71041399a4a0106364803f09e238747c78cbb02ee2b7c5c78041201a33cc1d683b7031e061469087cd1a3630a46738fa90d8a344a09bc893111a0efc44740d391a223540698866822b1f4c83b410387121f9a07fc61b12f100fe01f9033135e1b944d4403f9dee00fa06fca410206000204fc5f304cd00fe01f811a810b027c70a403f8d8240cc01f405b84ea20ba01fc4331c3a1b241a38889118a1a941ad80970452045406f808502de016c067803e810b0e44444823d217e23343ac812e80b71b241a3835b012e021470e8889022a40f43bc87dd0fae2314352822901be05bc2fe83dd0b6a230c02d83f7119a174c463405b8d922adc70e888902de0d6c6b3805b16b61104646405b8722189402d812d119a03fc1ca85d1017104563648085106e04441ad8097022a3ee4458412f872a02e2095cab7206213ba042cef7010a40cc46241278b7a086a090c20507d20bec3bc877b0fae099208cc6eb15cd03c610280f0810b021409081190d32341c2554119a066387408c8085119222240698864824b08ec5ca402784362a9c013833682431b040428850823b18e4687905a810b0214360811b919a1b944604085a066172408d80850b9210ca042c6c90042021470e8035047225d40b7838906b61a6408e869d0c723d145ca411d8d920084042835b0ae6082c20783d1016a3894557411b819e17244ba816f0862046c2b986d1023a3f0c79b859e823b17244ba816f0862046c0e0820a82370e2434e89850416103c23c8fb882331b241ad8096820f08a41a48008820b122c255403f863600fc22384411aa903f62188035047103ee1a4881e81f30e544f240f7822a20da07ac72d1bc903c610089f681df3a3444c40eb945e3362070cb9515bd01f607f8f69030a01f206fc2d912b103767158dd8805b00b400d821881b70f8c89b40b991361b9444c40b58006426405c80b481b30e141ad86c30466270a04fc68b07fd00ce32190af0066027a06ad099009620c43d180b9154e378a007d117001d01fe564807e81a70d240c140d18ae6049a062c2d10ff5030610b83ba815f09243a7409f8c8602bc857809f07f600f205fc12502562f3c1268d52817b19a41cd402b805632841198f85070e02e405a84a90e3602f422c8401017e201c55585fb1d9a076c1ae81311602385205fc64b005602e405a84a91f0a))) (q (q (ReplayFast.packedGroup 6 0x2e942f9861c8037017c028804f0092000c00a8545068e354402a89db0d1e3ec4026830104521e2c1c28413074212a41a18247075e00dc02c82330c6e03644ba8417016605dc21b82630076006a02fc051009e012400189e1068e354402a830104520e8425483430f160b9c1c2841316da098c662404d8092000c02783a1068e354425483430f1627841738385082601440dd8135049e098c026404f80a20d344b7404d86322db201bc051069a00dc3c5834712de025c0258d511e4a276c00183850f62206c02a80c112321a3c187804d0222047c1628313002a000c4ed868b21420f742a2852703fa0bdc37288bf115e020426b4049806e025a01fc6990c861b0c11984050d1a1a2c55790a1010e389455382191d3e10440f180230ada37cc3874037807e0d243c58036807f0d243c5888a8037403467e401985160a3c688400d84660e1c3618d510d16006400683c1007e37e4867801b045500fe119822b007e08cc6a890990d861aac00c800d070e0f0416787490476002400a81f104a21bbc15282a316fe2d345b88667057206ac06b8bc900d6114c22c8bc303b22f02006d0991aa208cc021823b00921b0c00c804300be0a946a88233059e1bbc33383af070e426411d8009009e1aac3a4806b086e018c2e68bc9199e35dc6ca8c4704a20c740064063870e08cc6a8804300be0a94035806311cd01ae49d875d0955018e1c386c3059e010c02f82a50d323d6c031868b1aa208cc377866701d20ebc347868d002a151434c80711f62291c476807d03be01ac2b44071802a151434c838709c22c44847833280c71a648478dd280bf354484c823b0466015e0f8822a809f391484c8d510476013c0f882a3048d013e119822a8033354484c80430476006400a8233009e199c229800a809f08cc0218d51213208ec39b8049848e08aa021cf650029006602182cf1aa2426411d86c30d1608cc56f88e711ca07c437782a501d2238c32a801880872f1c6a890990476002414380af1b0101066d682fe807f20443728818802328ac51689d10022286201cc0971d1a02e2017c0ef10f100a632382d101c5009e0448428802f070c55540159dee1b2400b8e4500de012456f835b068e387401480150952396c0fa8343004e178400986850dd217cc04f8d2d1a4e321c1148ee8804f07d40204015802e00546e580ed0081005656f80150037006c2f985f711bd006e46d860311c90056364835b012e012400a8adf007e3874013801b11b622dc454820507d214a46968daf0c72343a00dc01b0c3900a60678016804f21e446888cf003713c449f87db0efa194c0a74017802e012400a8adf007e13c4364835b1c3a006c11d84ab023a40645ca401b9c3a08ec364803f09e2005400b801b0052406401c84371c2a012456f835b1c3a2e540138e25005a2a9c04b8c1920b6054c4db85bd03c207ac6e7901b139a2dcc18286670ace00bc0218917009e11c408b81131546023c7f7866c807300a400b8adf0d920d6c70e80628053385434580170092005456f803f09e238741c3864b219e308c2df90dd0052373c80d86670072010c44588d511b22344114865700e1010e29488b7117e15ec40b40398072013c021814d1b6d013e4278b74808709443f98210807336c46ad825117ad00be45d88b7117e0d542fb857b1b7500ae2bd88be8053005c00a803f09e2387480c80948037005c00a84aa802f012400a86c906b6006c3218e151f861a2c04390a1002e24bc05a8218802f006c70a868b21420f7432180871f8607f43478049002a2b7c01f86c906b60d1c70e84a9002e025c0148e9f00fe02e4744877b0f76381c05640298d920d6c70e802b0035005e1ad84f100521adc00b402982a60fe45534017812e42846e784a907ea190c043823b0b560d1c017801704260b4440d80391d3e01fc01440178c8613c4182867509e613dc075917f0cd2201c00b402f89e20edc883830509e613dc0754029817210dc33582c50ce244ec09981f9034e00bc014804f00be19b43c78042809f340c27b8cb4808709443098cfb0b9633fa01ccb3f09ee3144619825116a100a60218028805f00bc0b488631bea219a017c8b91bea234a014c2db02fe433468b8169015600a4471401b8092005456f803f09e21b241ad8e1d00e6103c76a815315ca047400d8035005e0f2c11c8b95076e0b440098505143e01dc640804f008601ea00dc6c906b600540248073081e00fc278811d1daa2b9470e815315be105c00f801b0072015c11c85e1009e2e541db80130a0a01dc7f2807b886e32044d1817f034e345c4294073807e13c403d843300e501ee70e86c9007e13c400a804915be0d6c1a38e1509521a3c345811d20b6118401a83d300f62e541d883b7075619cc16886712002025c00985050c660dcc05c82db00ee162c45988d3119e057c4534077952e2e3c1288d0c809301dc08a804900ee15cc1c48e1d1c2a1edc347868b0d5202a44ff8a7d010a391455b81f51d163a3c1f980c70dbe42f411d853901ba0dc40fd40859c3a2b7c0248e150d52049403b85730712005434c80f30115012603b8573071202143e984e70b7a0122042c6c906b6005403b85730d32086c04d803f09e2136c80d848480ef1b241ad80770b4501ee77b823a80c7018c43c40778ad61f4c364835b00ee00fc2788e1d1f92) (ReplayFast.packedGroup 6 0x349a04dc8f10c7e024e00084aa805f134c816802e807f0e2401f40838092086203ed03511e101ee0ed810c807f15bc01f40738126029202ec3bd070e44c4163812f1b0500f635485970f4e1edc01e402791e2009c00080ae80a321b4039886880332d2404f8018804f23c4013805108b23bda028c8f100a240d47f2405191e2017401386a9103600546a890990006136426f87a700a23eec7ba848b009e2b7c026898880bb23c484c88f1004e1aa42018409206a12ac70a8fe500ba007c11a85e70ce2020a013c027020202ac03d807d0136100447040ab804e040437280ab080208bc47040ab8dca009c080809b0771009e055802700f302cc05a8079132d02d600084be8167026c04c8001151a2b9a013c027015e02ac054822b01322bea057c4011509009e33580ab004e01cc2558407023102ae22c80148153026c11540a3887a44da04fc443226d026e2fe91368133182489b4095889244da048c60f226d01ce3009136801f003c039408f803e059a045c0010115020600d8a548033020400c8c390512310200cc019051902363be8b22811700d400f8b871e2d022617985a90079021e10d829b002602165ac825118e9020e4c48ade81033444613828b1a31011e14e821f00b2011a03fc647064101f653487b480f729a44e440798be244da03bc6bb1d120242023c2ab008e0672039c1d100a501c660c826104aa39445ac4017802e11a2035c0170bd501a600b847680c7005c7e64061802e414a02fc0171f55016e00b901480ab005c74e4053802e1b32028c0171371013e00b8f50809b005c39c404b802e3d12024c0171bcd00fe00b86d6807b005c34b403b8106080a019d13701ea00ea016c3830955009e2fa9136804b005c1bf402387ce44da010c8b312aa21e200bca690d3225ba000c0170002128c00140018046005c1ab80210002160c360802c8047005c00081cf03860d4a010c0010c8600cc77b85030985005e84c8adf0c86005c00a84590c0a1b04019800f0002160c3348675058a16fc34884a3083208dc2ce81c90aaa163403581fd0c7e004436080970db202e474481690ee61ba4432805f10c5005e0008015002e00942a484fd0c86003c01081ed085e08ec19686bf046e1a6c2028697026200b420a84a7004615b41d9881b074a0ec44138027007a0ddc24a855d01920a0a01ec5bb01c100b6000836d0c860f5c4954025802a00042a08053226a12b200bc00106da190c361868d0d161aac2df803f0ad6005a008c01b15bd0006321800106b60e844ed881b0d1e1a2c7d880710b7d000684c8643007a1b04019823b00c6003c251804d0c7e1a6c000873f10062b7c00d864d026200446fc8aa7005a1b0c004868d0a5604a401280bf22320142016c6430d363d42008c03d00d60052000c00f0c8608dc01e801500c60b4c36a806b005a44ec008800115bd00464f8817106e9000600d803d009618fc00a800f00d62a9c74b8063005a190c251804d05a600042c980250aae28e41d580488003006c84c803d0d8200cc00a800f00d63894229863f154e3a5c0318df903fa190c11d84a3009a149c238866900c211642df86910ad205640088001113201541b286dd15c500063728a410002042c1a78589008206044a2401190f228c406f857b00222842025c6430d36101201ed1370c860054031803d074e0eac36186ab00e500f603182d3007a012c256403d8c8600540078003046e00f402980630d7e1a6c7a8804f0d22021c41285be809f000c00a803d00a6190c007802112ea04c484c881b00c60b4c413869b1ea208dc2a4804f076e1afc19686970a4a16742cc8f6b018a02e424483770192016a027c42f09fe01a201ec643001e000c0109099002a00942c9804f085e00cc2a0803c809f018c32190990762005435f80730a820f3c2928f6b009d01ce66e854880e3083c18481230d92116449d406b8c8611642e34051900a277418b805080c70054321867500c6116485780ba80c701c400786430cea0084031909900d6122426f803d082206dc334406b80c642bc30280bc80c7426403886430e7e01cc035803d00c501ae038806b0c861cfc039854905661afc00782370d3601dc2cb85090bd101de321807100d61cfc03985490d7e088a039c0710a8200cc031805380a60352031c42b00c501ae0078643046e19d47e886c31aa224ec34580a900d60b54557806315662a9c0618fbc80e3190c00184590b7e1a2c4ed406b8cd218bc2c9403380663bda031c00f0c8619d401285930cd100860108e2515f20e64485405f8d46177202ac8b3096e25548148e8c809f0cfc5978568802f37cc2eb400f85a20e1c7c2864b0d3614cc20a8017009e1c6c25489a31846328426482a9073e0e74574800e809f08cc027835911e1013e325869b070e013a007c0171d0e003c2b4862f0cd1003e33481cf001e0e8a00bc3870d36105402a805f070e1a6c20a88071f0a12a40128ca10bf6005c88f405f870e1a6c20a88071f0a017c38d8025194213242fd91070ad1017e1c3869b082a01567118806809f1b5c03c835d070e1a6c20a82310c9600f405a404d842629da024c9dd062500ee6cb81611b3100de1f482050036048433e867f0b6e2ccc26a401b8036254c652801b80a21e2c1a380370092000c1c2804f1aa2104c02a84a907420d0c18082290036)) (q (ReplayFast.packedGroup 6 0x3c4ba8952801f000c05688f1008a0004023800f0ef21dec3eb87bb006e15bc00b403791e22b7c01e80150a4e002c0098685006e0fa4266400f91e201140008009068e00f4005800f00263a2405c80a70c7600fa007c8f1008a00041c48009002a0d1c01e800b0006278c168800f009207f474480b900f601b44d180730072152202bc8f100120d64714404991e20b44004804315be0d64422865c801f23c4168800900862b7c1ac8347007a002c050800f047602e419e8b94808b004435840078ada001a01dc03d0016000c01d400791e20054003800880231bac4a640079eca001a006c8f100120d6400180b0801323c484c80a3008a000c005800906662b7c01e8873001a041a004c00915bd0036051823a801323c4006804f096e00440518045007a005429384d30f7a1df484c823b001204a4765810e801b23c4008800d11e2012400182e3158e268402b800b00220114098803d13de080463d821b000202da02bc00b00060114020404991e2011401e80490d8203dc47880490d82214447880490d822b7c0058011008a000c098803d0002003410d80f118f5010638a8020803723c4115801b007a36e402082052132298a02ac0031595014e478803d002a149c0058003124e254449c894105b61b04011875105f10146529803714c5012e5358a6f006e261a022c04b0dc601143ec804b808a0d12024c8f1000624ea022c8f1000624ec4788d510d820114023811b0096013c02486e8809f000c056404b91e20004342404991e20054293858f08ce17cc56f4047915e1b94453404592ea23c201ec00b012d00e6478897500020e241de86c10016029c32385e1013a09dc023403591e21b04001809309161224003400b91e20d6c005403393b203e44fa403180de152c038825b18f100ae36986d5000d007e4788359002a05dc0018131005a3ea435f8527068e0eac1d88235009a007c0188035096a14c4019803d04b632ac64c80b900720d843bd8c670f763f3c26984c1005632ca01ec8f1096a05dc0018131002a149c63e8c77017200e41b0877b18ae1eec7e784d3098200ac642403391e212d40bb8003026200542938b6116ba02e401c83610ef62d543dd8fcf09a613045b2802b805622c2016c29b003b0074042402791e20d641db8e2918310066478800306b60084478835b00061c52003c8f106b64264001806b009e1cfc5868f130766001c56f801910e602e401280270ea20174520402791e20004520821b00260e54691402591e2024404c8751000220ea00cc8f1009e42641ad800302622c3400c8ade800f02e447880072132206c1ad800302622b7c60c8025004e152c130825516b1009e86e821b154e07a44db9054804b30647d48c9f16be326c64a825b06c231e462d8aa71c4e05d200ccc190566086c0099090800f23c41ad8003068e426443980b915be44c416f8a410d420e5419d8225063e1e043ba808100890016478800306b60d1c84c80051226000c41a88f1068e40f43bd87bb0ee61dfc16c835b000604c400a85270cee134c25b88fb124a3064112831f072a2512002c91f122224744918df51241000e4788003003200542a284df000e009a001c8f1004a00542a2800300320d64016807d1fca00f410d881b156e1afc26c804d000a28f4070402d91e2006400a854509be001c0198027a1f200b40828b0c800b23c400380190196436406680150a8a009455b86bf09be136400180270ec22acc2a189d30092016c1d88005172a0ed2019c8f1003200542a28025156e0d6426f800300661cfc11d8127020a19cc07040338066012a024caa700922882025c8f1003200542a28025156e1afc1ac84df09b2000c255809b0116018410d8fbb00be022407083b100c500ce478802506b2005400c8545156e1afc26f84d90006101c10d848b009e015456f402591e20094008800c805b23c400a801909be09041c385450006000432382d100fe014c0474025802223c400c8015004e1514001802d000223c400a854500060092016c027015e009610d80131a3d006647880151eca23c400a85450006004484c800700321a3434586a90d7e003401286d10b7e08ec10d81f115bd0096008807d09da00cc0ee8acf00f208e402b401991e200542a280072132000c36180250daa0e1c1d8802d00a212ac25980e700320b5483787a30d22016404140198436004c56f89891f520064025405191e200542a286c3004a000c84c83b1070e000410d8adf131212ec026402d80fa03d2012c56b11e200542a2807d000e000c84c8f13004a03d40288a730c92150c034873704361994016806680a323c400a854500fa001c00180f52132026c25583d700a619bc10d802d01c1012e04f8b90805b23c411d804d0d222c82012c8f12132009200cc01900a1009647880150a8a00944e984b3164e1cdc172402591e200542a28ab31c460f5c81d400791e200542a283890ae6001c3b089d31565001e47880150a8a001c012802c800f23c440e80ab213215cc1c480150a8a0294255804b0746001a052c07d014902ae40d8a0c80ab01545ca407980f223c2052c4810b06189a005c8f106ae00444788a350dd2000c4788d910b92002c33388f10476010c338824715bd002e478800b0d9217247ac400b8b9208ec00540a39aa223c2049c8f10126103a04fcd2b0146) (ReplayFast.packedGroup 5 0x23c400a80030a4e00f40048347000a01140008007064e02b2003c00f0625000647881fd000a00040248016800b23c400a8f6507ba003c004800d003600644788009000e001402a84a3000200441ac8fa9001e00ac005800302622b7c01183bd0052009c01d832918fa0824019400591e20044004800f003e12d40018347002a149c0058005004200ba008c8f10012003c00f869506b23ea43ac801900450016007803d002600140048347007a37d405c400591e2002400780070056007c34a84b506b23ea43608011068e00f400a8527003a134c3de877d00463a341b98a7100020012011c0090016000c007813115be3944018854b00e22d7a00ec8f1000e1b0400780f70079001647880070d82003c0048015068e00f42938005003a134c25187bd011a012a00fc8f1002a00241ac86bf0099007647880070d82214200dc8f100120d647d4800f0056000c56f8011002a1afc1a3800b075638a4026823b096a1a544998373009e00743a88953003e006c029401d91e2000c007800906b20d1c01e80150a4e002c168802300ee1dec3dd801d09a5008e56f803d040a0804434400d91e2000c004800b001e04c456f800d0046015400082d10032021a011c04511e2000c005800f02622b7c01e800105a2021c00ec02100271b9458e400d80060024005800f02622b7c00c8c18800f23c40058003001e04c456f8007001a015402182d1009222cc02b87151831003647880070012002c001800f02622b7c0088015007a0034000804305a201242a4803500ae306441d8117004a008c6ac8d8500ea2f52006c007070e0074072856d11e2002400e8015000e192c19680130016000c00780110ea204c456f8359068e00f4293800d047600b40fe832701b6294c55d80a9106500764788013002200241a3803d002a149c00e803705b214b406d8023156900de478800b0006003c00880090ea22b7c1ac805100790076478882d000d004e0078011107d001e478800f0022004c000800700aa20fc4788adf002200241ac8347007a0054293852d064e0b6410089de800f23c400880130002000c45d801301b623c400880011156003c32480068027002c00988f1003a002c10d8003001e04c456f8015006e009404a8f6516b100de005821b0006003c0988041190d0076478800b0012086c001800f02620d6400a8347007a005c01b845d225600746438873107603fc898401d91e200240058003001e04c456f8359004a08d400e40378016000c007813115be31fc0128d26802f23c4007800906b20d1c01e80150a4e002c032803b113e23ca007c8f1001e25d4008894911e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26874 : (runProg 6 (evenMask 217) (s26874,get4 s26874 0) p26874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h96 h103 h104 h109 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R Z5297 u112 112) u127 127),Z875,Z875⟩,⟨Z1752,Z6897,Z1752,Z1752⟩,Z2678⟩,⟨⟨(R Z189 u76 76),(R (R Z4797 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1073 u87 87),Z5678,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u104 Z1953 104),Z7088,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z421 65),(R Z4919 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5859 u127 127),Z1316,Z1316⟩,⟨Z2219,(R Z7442 u116 116),Z2219,Z2219⟩,Z3355⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5096 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z6786,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2440 109),(R Z7695 u116 116),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4395 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5371,Z915,Z915⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z269,(R (R (R Z4842 u12 12) u76 76) u112 112),Z269,Z269⟩,⟨Z1113,(R Z5707 u127 127),Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z7128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z473,Z4957,Z473,Z473⟩,⟨Z1368,Z6126,Z1368,Z1368⟩,⟨Z2239,Z7535,Z2239,Z2239⟩,Z3415⟩,⟨⟨Z702,(R Z5148 u84 84),Z702,Z702⟩,⟨Z1591,Z6814,Z1591,Z1591⟩,⟨(R u121 Z2547 121),(R Z7768 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4749 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,Z5410,Z972,Z972⟩,⟨Z1827,Z6985,Z1827,Z1827⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5752 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7223,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R Z515 u12 12),Z5026,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,Z6715,Z1391,Z1391⟩,⟨Z2271,Z7589,Z2271,Z2271⟩,Z3469⟩,⟨⟨(R u71 Z739 71),(R Z5185 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6840,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R Z2608 u116 116),Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4769 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R Z5493 u112 112) u127 127),Z989,Z989⟩,⟨(R Z1868 u116 116),Z7060,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5800 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2175,Z7299,Z2175,Z2175⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z626,(R Z5063 u84 84),Z626,Z626⟩,⟨Z1461,Z6739,Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),Z7619,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3522⟩,⟨⟨Z811,Z5220,Z811,Z811⟩,⟨Z1717,Z6878,Z1717,Z1717⟩,Z2659,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,(R Z5309 u127 127),Z887,Z887⟩,⟨Z1756,Z6904,Z1756,Z1756⟩,Z2682⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4804 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R Z5690 u112 112),Z1077,Z1077⟩,⟨(R u104 Z1961 104),Z7096,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R Z5871 u127 127),Z1328,Z1328⟩,⟨Z2223,Z7491,Z2223,Z2223⟩,Z3373⟩,⟨⟨Z683,(R (R Z5108 u84 84) u112 112),Z683,Z683⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6795,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u64 Z2464 64),Z7719,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4667 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5381 u127 127),Z926,Z926⟩,⟨Z1799,Z6955,Z1799,Z1799⟩,Z2755⟩,⟨⟨Z289,(R (R Z4854 u12 12) u76 76),Z289,Z289⟩,⟨Z1124,(R Z5724 u127 127),Z1124,Z1124⟩,⟨(R u104 Z2075 104),Z7138,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 Z3046 121)⟩,⟨⟨Z485,(R Z4978 u127 127),Z485,Z485⟩,⟨Z1376,Z6166,Z1376,Z1376⟩,⟨Z2243,Z7548,Z2243,Z2243⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R (R Z5158 u84 84) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1635 96),Z6818,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2556,(R Z7792 u116 116),Z2556,Z2556⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5416 u127 127),Z976,Z976⟩,⟨Z1834,Z7002,Z1834,Z1834⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z4873 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u32 32),(R Z5768 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7253,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z531,(R Z5038 u112 112),Z531,Z531⟩,⟨Z1396,Z6719,Z1396,Z1396⟩,⟨(R (R Z2290 u76 76) u112 112),Z7594,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3489⟩,⟨⟨(R u71 Z746 71),(R (R Z5192 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6847,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,(R Z5508 u127 127),Z996,Z996⟩,⟨(R Z1897 u45 45),Z7069,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z4899 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z5839 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,Z7322,Z2185,Z2185⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u109 Z632 109),(R (R Z5072 u84 84) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1479,Z6749,Z1479,Z1479⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7630 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z840 65),(R Z5234 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6884,Z1729,Z1729⟩,(R Z2663 u116 116),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4023 u12 12) u76 76) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z5318,Z907,Z907⟩,⟨Z1760,Z6923,Z1760,Z1760⟩,Z2686⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4809 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5695,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),Z7104,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨Z1339,Z5970,Z1339,Z1339⟩,⟨Z2230,Z7505,Z2230,Z2230⟩,Z3382⟩,⟨⟨Z690,(R Z5132 u84 84),Z690,Z690⟩,⟨Z1553,(R Z6804 u116 116),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7738,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4737 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5399 u112 112),Z943,Z943⟩,⟨Z1815,Z6962,Z1815,Z1815⟩,Z2764⟩,⟨⟨Z295,(R (R Z4859 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5736 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u112 112),(R Z7168 u116 116),(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R u104 (R Z2080 u103 103) 104) u112 112)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z489 u76 76),(R Z5005 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1381,Z6410,Z1381,Z1381⟩,⟨Z2248,(R Z7576 u116 116),Z2248,Z2248⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R Z5172 u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1643 96),Z6828,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7828 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5457 u112 112),Z980,Z980⟩,⟨Z1848,(R Z7020 u116 116),Z1848,Z1848⟩,Z2825⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R Z4884 u12 12) u76 76) u112 112),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u96 Z1223 96),Z5779,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7261,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z541 u76 76),Z5044,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1415 u12 12) u32 32),Z6724,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u109 Z2323 109),Z7602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩,⟨⟨Z754,Z5199,Z754,Z754⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2632,Z3775⟩⟩,⟨⟨⟨Z157,(R (R (R Z4783 u12 12) u76 76) u127 127),Z157,Z157⟩,⟨Z1044,Z5556,Z1044,Z1044⟩,⟨(R Z1920 u103 103),Z7075,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1280 121),(R (R Z5846 u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7398,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u109 Z641 109),(R Z5082 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1487,Z6754,Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z7639,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u65 Z849 65),(R Z5270 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,Z6888,Z1738,Z1738⟩,Z2669,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z911 u84 84),Z5331,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1764,Z6933,Z1764,Z1764⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5701 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z7116 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z461 u12 12),Z4950,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1347,Z6066,Z1347,Z1347⟩,⟨Z2235,Z7515,Z2235,Z2235⟩,Z3388⟩,⟨⟨Z695,(R (R Z5137 u84 84) u127 127),Z695,Z695⟩,⟨(R Z1578 u32 32),Z6809,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2538 121),(R Z7752 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R (R (R Z4744 u12 12) u76 76) u112 112),Z35,Z35⟩,⟨(R Z967 u84 84),Z5403,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z6975,Z1820,Z1820⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z304 7),(R (R Z4864 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5742 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z7204,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3088 64)⟩,⟨⟨Z493,Z5018,Z493,Z493⟩,⟨Z1387,(R Z6702 u116 116),Z1387,Z1387⟩,⟨Z2256,Z7584,Z2256,Z2256⟩,Z3447⟩,⟨⟨(R u7 Z723 7),(R Z5178 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6835,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7851 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R Z5466 u112 112),Z985,Z985⟩,⟨(R u104 Z1855 104),Z7055,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2836⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5785 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z7290 u116 116),Z2164,Z2164⟩,(R u64 Z3219 64)⟩,⟨⟨Z599,(R Z5056 u127 127),Z599,Z599⟩,⟨(R u96 Z1427 96),Z6734,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2332 109),(R Z7610 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3512⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5212,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),(R Z6867 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z3782⟩⟩,⟨⟨⟨Z164,(R (R (R Z4792 u12 12) u76 76) u112 112),Z164,Z164⟩,⟨Z1058,Z5666,Z1058,Z1058⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7084,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),(R Z4911 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5852 u112 112) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2207,Z7413,Z2207,Z2207⟩,Z3328⟩,⟨⟨Z653,(R (R Z5087 u84 84) u127 127),Z653,Z653⟩,⟨(R Z1498 u125 125),Z6779,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2406,(R Z7658 u116 116),Z2406,Z2406⟩,Z3568⟩,⟨⟨(R u65 Z856 65),(R Z5292 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6892,Z1744,Z1744⟩,Z2674,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z5301,Z877,Z877⟩,⟨Z1753,Z6898,Z1753,Z1753⟩,Z2679⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1074,(R Z5679 u127 127),Z1074,Z1074⟩,⟨(R u104 Z1954 104),Z7091,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4920 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z5860,Z1317,Z1317⟩,⟨Z2220,(R Z7472 u116 116),Z2220,Z2220⟩,Z3357⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5100 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z6791 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z7703 u116 116),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4473,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z916 u84 84),(R Z5372 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1789,Z6942,Z1789,Z1789⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z270,(R (R Z4847 u12 12) u76 76),Z270,Z270⟩,⟨Z1114,(R Z5710 u112 112),Z1114,Z1114⟩,⟨(R u104 Z2068 104),Z7134,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z3032 57)⟩,⟨⟨Z476,(R Z4959 u112 112),Z476,Z476⟩,⟨Z1369,Z6134,Z1369,Z1369⟩,⟨Z2240,(R Z7537 u116 116),Z2240,Z2240⟩,Z3420⟩,⟨⟨Z703,(R (R Z5150 u84 84) u112 112),Z703,Z703⟩,⟨(R (R Z1605 u87 87) u127 127),Z6815,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z7769,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5411 u127 127),Z973,Z973⟩,⟨Z1828,Z6988,Z1828,Z1828⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4870 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5754 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z7224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R Z517 u12 12),Z5027,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,Z6716,Z1392,Z1392⟩,⟨Z2276,Z7590,Z2276,Z2276⟩,Z3470⟩,⟨⟨(R u71 Z740 71),(R (R Z5186 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6841,Z1659,Z1659⟩,(R Z2610 u116 116),Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z5496,Z990,Z990⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨(R u71 Z362 71),(R (R Z4894 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1268 121),(R (R Z5801 u112 112) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z7300,Z2177,Z2177⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z628,(R (R Z5066 u84 84) u112 112),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z6744,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7621 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R Z5221 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z6879 u116 116),Z1723,Z1723⟩,(R Z2660 u116 116),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,(R Z5312 u127 127),Z895,Z895⟩,⟨Z1757,(R Z6915 u116 116),Z1757,Z1757⟩,Z2683⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5691 u112 112),Z1079,Z1079⟩,⟨(R u104 Z1962 104),Z7097,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z430 65),Z4932,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R Z5872 u127 127),Z1331,Z1331⟩,⟨Z2224,Z7494,Z2224,Z2224⟩,Z3375⟩,⟨⟨Z684,(R Z5127 u84 84),Z684,Z684⟩,⟨(R u126 Z1544 126),Z6796,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2473 64),(R Z7728 u116 116),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4726 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z5385,Z938,Z938⟩,⟨Z1805,(R Z6957 u116 116),Z1805,Z1805⟩,Z2757⟩,⟨⟨Z292,(R (R Z4856 u12 12) u76 76),Z292,Z292⟩,⟨Z1126,(R Z5732 u112 112),Z1126,Z1126⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),(R Z7143 u116 116),(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,(R u121 Z3047 121)⟩,⟨⟨Z486,Z4998,Z486,Z486⟩,⟨Z1377,Z6306,Z1377,Z1377⟩,⟨Z2244,(R Z7550 u116 116),Z2244,Z2244⟩,Z3427⟩,⟨⟨(R u7 Z710 7),(R Z5159 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1637 96),Z6819,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2560,Z7799,Z2560,Z2560⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5417 u127 127),Z977,Z977⟩,⟨Z1838,(R Z7007 u116 116),Z1838,Z1838⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4874 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,(R Z5771 u112 112),Z1205,Z1205⟩,⟨Z2136,Z7254,Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨Z535,(R Z5040 u112 112),Z535,Z535⟩,⟨Z1398,Z6720,Z1398,Z1398⟩,⟨(R Z2292 u76 76),(R Z7595 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3498⟩,⟨⟨(R u71 Z748 71),Z5193,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z6848,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2619,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4780 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5533,Z1023,Z1023⟩,⟨(R u109 Z1902 109),Z7072,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2878⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5841 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z7328,Z2186,Z2186⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u109 Z635 109),(R Z5073 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1481,Z6750,Z1481,Z1481⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7631,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3546⟩,⟨⟨(R u65 Z843 65),(R Z5261 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6885,Z1734,Z1734⟩,(R Z2664 u116 116),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4024 u12 12) u76 76) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5321,Z908,Z908⟩,⟨Z1761,Z6924,Z1761,Z1761⟩,Z2687⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4810 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5696,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z7105 u116 116),Z1968,Z1968⟩,(R u121 Z2962 121)⟩,⟨⟨Z450,(R Z4945 u112 112),Z450,Z450⟩,⟨Z1340,(R Z6022 u116 116),Z1340,Z1340⟩,⟨Z2232,Z7508,Z2232,Z2232⟩,Z3384⟩,⟨⟨Z691,(R Z5133 u84 84),Z691,Z691⟩,⟨Z1564,Z6806,Z1564,Z1564⟩,⟨(R u57 Z2515 57),(R Z7739 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4739 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5400 u112 112),Z958,Z958⟩,⟨(R Z1816 u103 103),Z6964,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R Z2766 u125 125)⟩,⟨⟨Z296,(R (R (R Z4861 u12 12) u76 76) u112 112),Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5737 u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u112 112),(R Z7170 u116 116),(R (R u104 (R Z2081 u103 103) 104) u112 112),(R (R u104 (R Z2081 u103 103) 104) u112 112)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z490 u76 76),(R Z5011 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1384,(R Z6526 u116 116),Z1384,Z1384⟩,⟨Z2250,Z7578,Z2250,Z2250⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R (R Z5173 u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1644 96),Z6829,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7830 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z5461,Z982,Z982⟩,⟨(R u104 Z1849 104),(R Z7032 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2826⟩,⟨⟨Z334,(R (R (R Z4885 u12 12) u76 76) u112 112),Z334,Z334⟩,⟨(R u96 Z1228 96),Z5780,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7262,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z543 u76 76),(R Z5046 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z6729 u116 116),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R u109 Z2325 109),(R Z7603 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨Z758,(R Z5201 u112 112),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2635,Z3776⟩⟩,⟨⟨⟨Z160,(R (R Z4784 u12 12) u76 76),Z160,Z160⟩,⟨Z1046,(R Z5656 u112 112),Z1046,Z1046⟩,⟨Z1924,Z7078,Z1924,Z1924⟩,(R u104 Z2920 104)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4904 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1282,(R Z5848 u112 112),Z1282,Z1282⟩,⟨Z2194,Z7407,Z2194,Z2194⟩,Z3322⟩,⟨⟨(R u109 Z644 109),(R Z5083 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z6757,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2393 126),(R Z7641 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3563⟩,⟨⟨(R u65 Z851 65),Z5271,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,Z6889,Z1740,Z1740⟩,Z2670,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z912 u84 84),(R Z5366 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1765,Z6936,Z1765,Z1765⟩,Z2735⟩,⟨⟨Z247,(R (R (R Z4825 u12 12) u76 76) u127 127),Z247,Z247⟩,⟨Z1107,(R Z5704 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z7119,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z462 u12 12),(R Z4951 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1349,Z6090,Z1349,Z1349⟩,⟨Z2236,Z7518,Z2236,Z2236⟩,Z3390⟩,⟨⟨Z696,(R Z5138 u84 84),Z696,Z696⟩,⟨(R u96 Z1580 96),Z6810,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2541 121),Z7753,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4745 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5405,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1821,Z6978,Z1821,Z1821⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z305 7),(R (R Z4865 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5744,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7211,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u64 Z3089 64)⟩,⟨⟨Z509,Z5019,Z509,Z509⟩,⟨Z1388,(R Z6710 u116 116),Z1388,Z1388⟩,⟨Z2259,Z7585,Z2259,Z2259⟩,Z3449⟩,⟨⟨(R u7 Z725 7),(R Z5180 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6836,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2596,(R Z7852 u116 116),Z2596,Z2596⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,(R Z5488 u112 112),Z986,Z986⟩,⟨(R u104 Z1857 104),Z7057,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2848⟩,⟨⟨(R u7 Z339 7),(R (R Z4889 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5787 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,Z7294,Z2167,Z2167⟩,(R u64 Z3220 64)⟩,⟨⟨Z620,(R Z5058 u84 84),Z620,Z620⟩,⟨(R u96 Z1433 96),Z6735,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2334 109),Z7614,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3517⟩,⟨⟨(R u96 Z787 96),(R Z5215 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1704 65),Z6868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z3783⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4793 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1067,Z5670,Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z7085,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),(R Z4912 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u58 58),Z5854,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2210,Z7416,Z2210,Z2210⟩,Z3351⟩,⟨⟨Z654,(R Z5090 u84 84),Z654,Z654⟩,⟨(R Z1499 u125 125),Z6780,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z7674,Z2407,Z2407⟩,Z3569⟩,⟨⟨Z859,(R Z5293 u112 112),Z859,Z859⟩,⟨Z1746,Z6893,Z1746,Z1746⟩,Z2675,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3947 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z5302 u127 127),Z879,Z879⟩,⟨Z1754,(R Z6899 u116 116),Z1754,Z1754⟩,Z2680⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4802 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1075 u87 87),(R Z5687 u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1955,Z7092,Z1955,Z1955⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z424 65),Z4921,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z5862 u127 127),Z1322,Z1322⟩,⟨Z2221,(R Z7484 u116 116),Z2221,Z2221⟩,Z3359⟩,⟨⟨Z679,(R (R Z5101 u84 84) u127 127),Z679,Z679⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6793,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u64 Z2460 64),(R Z7710 u116 116),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4651 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5375 u112 112),Z917,Z917⟩,⟨Z1790,Z6946,Z1790,Z1790⟩,(R Z2745 u61 61)⟩,⟨⟨Z287,(R (R (R Z4848 u12 12) u76 76) u127 127),Z287,Z287⟩,⟨Z1115,(R Z5716 u127 127),Z1115,Z1115⟩,⟨(R u104 Z2069 104),Z7136,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u57 Z3033 57)⟩,⟨⟨Z483,Z4970,Z483,Z483⟩,⟨Z1372,Z6138,Z1372,Z1372⟩,⟨Z2241,Z7542,Z2241,Z2241⟩,Z3422⟩,⟨⟨Z704,(R Z5151 u84 84),Z704,Z704⟩,⟨(R u96 Z1633 96),(R Z6816 u116 116),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2550 121),(R Z7774 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5414 u127 127),Z974,Z974⟩,⟨Z1832,(R Z6990 u116 116),Z1832,Z1832⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4871 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5758,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z7225 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z518 u12 12),(R Z5028 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,Z6717,Z1393,Z1393⟩,⟨Z2282,Z7591,Z2282,Z2282⟩,Z3471⟩,⟨⟨(R u71 Z742 71),(R Z5190 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2611,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4775 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,(R Z5498 u127 127),Z992,Z992⟩,⟨(R Z1893 u45 45),Z7064,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4895 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5806 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z7303,Z2180,Z2180⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u109 Z629 109),(R Z5068 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7627,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3530⟩,⟨⟨(R u1 Z817 1),Z5225,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z6881 u116 116),Z1724,Z1724⟩,(R Z2661 u116 116),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4009 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5313,Z897,Z897⟩,⟨Z1758,Z6919,Z1758,Z1758⟩,Z2684⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4807 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5692 u112 112) u127 127),Z1082,Z1082⟩,⟨(R u104 Z1963 104),Z7100,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5954,Z1336,Z1336⟩,⟨Z2226,Z7497,Z2226,Z2226⟩,Z3376⟩,⟨⟨Z686,(R Z5128 u84 84),Z686,Z686⟩,⟨(R u126 Z1545 126),Z6799,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,(R Z7730 u116 116),Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4734 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5389 u127 127),Z940,Z940⟩,⟨(R Z1813 u103 103),Z6960,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2758⟩,⟨⟨Z293,(R (R Z4857 u12 12) u76 76),Z293,Z293⟩,⟨Z1127,(R Z5733 u112 112),Z1127,Z1127⟩,⟨(R (R u104 (R Z2078 u103 103) 104) u112 112),Z7149,(R (R u104 (R Z2078 u103 103) 104) u112 112),(R (R u104 (R Z2078 u103 103) 104) u112 112)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z487 u76 76),Z4999,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1378,Z6318,Z1378,Z1378⟩,⟨Z2245,(R Z7562 u116 116),Z2245,Z2245⟩,Z3428⟩,⟨⟨(R u7 Z713 7),(R Z5163 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1638 96),Z6820,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2563,(R Z7801 u116 116),Z2563,Z2563⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,Z5421,Z978,Z978⟩,⟨(R u104 Z1845 104),Z7013,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u32 32),(R Z5772 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,(R Z7255 u116 116),Z2145,Z2145⟩,(R u126 Z3205 126)⟩,⟨⟨Z538,(R (R Z5041 u112 112) u127 127),Z538,Z538⟩,⟨Z1403,Z6721,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u112 112),Z7596,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3500⟩,⟨⟨(R u71 Z749 71),Z5194,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6849,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R Z5541 u127 127),Z1028,Z1028⟩,⟨(R u109 Z1905 109),Z7073,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2885⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4901 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1277 121),(R (R Z5842 u112 112) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z7349,Z2187,Z2187⟩,Z3317⟩,⟨⟨Z637,(R Z5076 u84 84),Z637,Z637⟩,⟨Z1484,Z6751,Z1484,Z1484⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7632 u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3547⟩,⟨⟨(R u65 Z845 65),(R Z5267 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,Z2667,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4045 u12 12) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z5322,Z909,Z909⟩,⟨Z1762,Z6925,Z1762,Z1762⟩,Z2690⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5697 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1975,Z7107,Z1975,Z1975⟩,(R u121 Z2963 121)⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨Z2233,(R Z7510 u116 116),Z2233,Z2233⟩,Z3385⟩,⟨⟨Z692,(R Z5135 u84 84),Z692,Z692⟩,⟨Z1566,Z6807,Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z7740,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4741 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5401 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1817 u103 103),(R Z6969 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2767 u125 125)⟩,⟨⟨Z297,(R (R Z4862 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1137 7),Z5740,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z7200 u116 116),Z2083,Z2083⟩,(R Z3069 u127 127)⟩,⟨⟨Z491,Z5012,Z491,Z491⟩,⟨Z1385,(R Z6594 u116 116),Z1385,Z1385⟩,⟨Z2253,Z7579,Z2253,Z2253⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R (R Z5176 u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1646 96),Z6830,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2584 u58 58),Z7831,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,Z5462,Z983,Z983⟩,⟨(R u104 Z1851 104),Z7039,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2827⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5782 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7263 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z544 u76 76),Z5052,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 Z1421 96),Z6732,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u109 Z2326 109),Z7605,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5206,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),(R Z6861 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,Z3778⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4787 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1049,(R Z5662 u127 127),Z1049,Z1049⟩,⟨Z1931,Z7082,Z1931,Z1931⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z387,(R Z4905 u84 84),Z387,Z387⟩,⟨Z1288,(R Z5850 u112 112),Z1288,Z1288⟩,⟨Z2196,(R Z7409 u116 116),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z646,(R Z5085 u84 84),Z646,Z646⟩,⟨(R Z1496 u125 125),Z6760,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2394 126),(R Z7650 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3564⟩,⟨⟨(R u65 Z853 65),(R Z5276 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,Z6890,Z1741,Z1741⟩,Z2672,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z5367,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,Z6937,Z1773,Z1773⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z267,(R (R Z4839 u12 12) u76 76),Z267,Z267⟩,⟨Z1108,Z5705,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z7124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z464 u12 12),Z4952,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R Z6094 u116 116),Z1358,Z1358⟩,⟨Z2237,(R Z7520 u116 116),Z2237,Z2237⟩,Z3412⟩,⟨⟨Z699,(R Z5142 u84 84),Z699,Z699⟩,⟨(R u96 Z1582 96),Z6811,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2542 121),(R Z7757 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4746 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u87 87),Z5406,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1822,(R Z6980 u116 116),Z1822,Z1822⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4866 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5745,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z7216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3091⟩,⟨⟨Z512,(R Z5020 u127 127),Z512,Z512⟩,⟨Z1389,Z6713,Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R Z7586 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3454⟩,⟨⟨(R u71 Z733 71),(R Z5181 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6837 u116 116),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2605,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z987,(R Z5490 u112 112),Z987,Z987⟩,⟨Z1859,Z7058,Z1859,Z1859⟩,Z2851⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z5788 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z7297,Z2171,Z2171⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z621 u45 45),(R Z5059 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6736,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u109 Z2336 109),Z7615,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3519⟩,⟨⟨(R u96 Z798 96),Z5216,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1712,Z6870,Z1712,Z1712⟩,Z2657,Z3789⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4794 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1070 u87 87),(R Z5671 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 Z1951 104),Z7086,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4914 u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5855,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2216,(R Z7421 u116 116),Z2216,Z2216⟩,Z3352⟩,⟨⟨Z657,(R Z5093 u84 84),Z657,Z657⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6782,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2423 u45 45),(R Z7683 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3570⟩,⟨⟨Z864,(R Z5294 u112 112),Z864,Z864⟩,⟨Z1749,Z6894,Z1749,Z1749⟩,Z2676,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5306 u127 127),Z882,Z882⟩,⟨Z1755,Z6900,Z1755,Z1755⟩,Z2681⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4803 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R Z5689 u112 112),Z1076,Z1076⟩,⟨Z1957,(R Z7093 u116 116),Z1957,Z1957⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z427 65),(R Z4930 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5868 u127 127),Z1325,Z1325⟩,⟨Z2222,Z7490,Z2222,Z2222⟩,Z3372⟩,⟨⟨Z680,(R Z5106 u84 84),Z680,Z680⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6794,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2461,(R Z7716 u116 116),Z2461,Z2461⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4659 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5376,Z922,Z922⟩,⟨Z1791,Z6952,Z1791,Z1791⟩,Z2746⟩,⟨⟨Z288,(R (R (R Z4852 u12 12) u76 76) u112 112),Z288,Z288⟩,⟨Z1118,(R Z5718 u112 112),Z1118,Z1118⟩,⟨(R u104 Z2072 104),Z7137,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3034 57)⟩,⟨⟨Z484,Z4976,Z484,Z484⟩,⟨Z1375,Z6158,Z1375,Z1375⟩,⟨Z2242,(R Z7544 u116 116),Z2242,Z2242⟩,Z3424⟩,⟨⟨Z705,(R Z5155 u84 84),Z705,Z705⟩,⟨(R u96 Z1634 96),Z6817,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2551 121),(R Z7780 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z975,Z5415,Z975,Z975⟩,⟨Z1833,Z7000,Z1833,Z1833⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4872 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1195,(R Z5760 u127 127),Z1195,Z1195⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7244,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z3121 u116 116)⟩,⟨⟨Z519,(R Z5036 u112 112),Z519,Z519⟩,⟨Z1394,Z6718,Z1394,Z1394⟩,⟨(R Z2289 u112 112),Z7593,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3472⟩,⟨⟨(R u71 Z745 71),(R (R Z5191 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z6846 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2612 u116 116),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,(R Z5505 u127 127),Z994,Z994⟩,⟨Z1894,(R Z7066 u116 116),Z1894,Z1894⟩,(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5838 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,Z7316,Z2183,Z2183⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z631,(R Z5071 u84 84),Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6746 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7628 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3531⟩,⟨⟨(R u1 Z823 1),Z5229,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z6883 u116 116),Z1726,Z1726⟩,(R Z2662 u116 116),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4022 u12 12) u76 76) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5316,Z899,Z899⟩,⟨Z1759,Z6922,Z1759,Z1759⟩,Z2685⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4808 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5693,Z1088,Z1088⟩,⟨(R u104 Z1965 104),Z7103,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2957 121)⟩,⟨⟨Z436,(R Z4936 u127 127),Z436,Z436⟩,⟨Z1337,Z5958,Z1337,Z1337⟩,⟨Z2228,(R Z7499 u116 116),Z2228,Z2228⟩,Z3378⟩,⟨⟨Z689,(R (R Z5131 u84 84) u112 112),Z689,Z689⟩,⟨(R u126 Z1546 126),Z6802,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z7737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4736 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R Z5397 u112 112),Z942,Z942⟩,⟨(R Z1814 u103 103),Z6961,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2761⟩,⟨⟨Z294,(R (R (R Z4858 u12 12) u76 76) u127 127),Z294,Z294⟩,⟨Z1128,(R Z5734 u112 112),Z1128,Z1128⟩,⟨(R u104 (R Z2079 u103 103) 104),Z7151,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z488 u76 76),Z5000,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,(R Z6342 u116 116),Z1379,Z1379⟩,⟨Z2247,Z7568,Z2247,Z2247⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R (R Z5164 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1640 96),(R Z6827 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2576,(R Z7813 u116 116),Z2576,Z2576⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,Z5450,Z979,Z979⟩,⟨Z1846,(R Z7014 u116 116),Z1846,Z1846⟩,Z2821⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1222 96),(R (R Z5773 u112 112) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z7256,Z2151,Z2151⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z540 u76 76),Z5043,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1409,Z6722,Z1409,Z1409⟩,⟨(R (R Z2294 u76 76) u112 112),Z7601,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3501⟩,⟨⟨(R u71 Z751 71),Z5196,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6854 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2623,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u12 12) u76 76),Z141,Z141⟩,⟨Z1032,Z5553,Z1032,Z1032⟩,⟨(R u109 Z1914 109),Z7074,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u104 Z2907 104)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5845 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,(R Z7393 u116 116),Z2188,Z2188⟩,Z3318⟩,⟨⟨(R u109 Z638 109),(R (R Z5081 u84 84) u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1485,Z6753,Z1485,Z1485⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7636,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3548⟩,⟨⟨(R u65 Z847 65),Z5268,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z6887,Z1736,Z1736⟩,Z2668,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5326 u127 127),Z910,Z910⟩,⟨Z1763,Z6928,Z1763,Z1763⟩,Z2692⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4817 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5700,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z7114,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z460,Z4947,Z460,Z460⟩,⟨Z1346,Z6058,Z1346,Z1346⟩,⟨Z2234,Z7512,Z2234,Z2234⟩,Z3386⟩,⟨⟨Z693,(R Z5136 u84 84),Z693,Z693⟩,⟨(R Z1574 u32 32),Z6808,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2535 121),(R Z7746 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4742 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5402 u112 112) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1818,Z6973,Z1818,Z1818⟩,(R Z2769 u125 125)⟩,⟨⟨Z298,(R (R Z4863 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z7202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3071⟩,⟨⟨(R Z492 u76 76),(R Z5014 u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1386,Z6614,Z1386,Z1386⟩,⟨Z2254,Z7581,Z2254,Z2254⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1649 96),Z6832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7849 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z984,(R Z5463 u127 127),Z984,Z984⟩,⟨Z1853,Z7054,Z1853,Z1853⟩,Z2830⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5783,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7288 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z545,(R Z5053 u127 127),Z545,Z545⟩,⟨Z1424,Z6733,Z1424,Z1424⟩,⟨(R u109 Z2330 109),Z7608,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3509⟩,⟨⟨(R Z780 u12 12),(R Z5207 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z6865,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z3780⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4790 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1054,(R Z5665 u112 112),Z1054,Z1054⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7083,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),(R Z4909 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5851 u112 112) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,Z7412,Z2198,Z2198⟩,Z3326⟩,⟨⟨Z652,(R Z5086 u84 84),Z652,Z652⟩,⟨(R Z1497 u125 125),Z6764,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,Z7651,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u65 Z854 65),Z5279,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6891,Z1743,Z1743⟩,Z2673,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u84 84),Z5368,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z268,(R (R Z4840 u12 12) u76 76),Z268,Z268⟩,⟨Z1110,(R Z5706 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R Z7126 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z472,Z4956,Z472,Z472⟩,⟨Z1363,Z6098,Z1363,Z1363⟩,⟨Z2238,(R Z7529 u116 116),Z2238,Z2238⟩,Z3413⟩,⟨⟨Z701,(R (R Z5147 u84 84) u127 127),Z701,Z701⟩,⟨(R u96 Z1585 96),Z6812,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2544 121),(R Z7764 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4748 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5407 u127 127),Z971,Z971⟩,⟨Z1826,Z6983,Z1826,Z1826⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5749 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z7217,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3107⟩,⟨⟨(R Z514 u12 12),(R Z5022 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,Z6714,Z1390,Z1390⟩,⟨(R Z2266 u12 12),Z7588,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3458⟩,⟨⟨(R u71 Z736 71),(R (R Z5182 u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6839,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R Z2607 u116 116),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,(R Z5492 u112 112),Z988,Z988⟩,⟨(R u104 Z1862 104),Z7059,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2852⟩,⟨⟨(R u7 Z342 7),(R (R Z4891 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5796 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z7298,Z2173,Z2173⟩,Z3231⟩,⟨⟨(R Z625 u45 45),(R Z5061 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,⟨(R u109 Z2339 109),(R Z7616 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3521⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5219,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1715,(R Z6872 u116 116),Z1715,Z1715⟩,Z2658,Z3799⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4796 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u87 87),(R Z5673 u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u104 Z1952 104),Z7087,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R Z4915 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5856 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2217,Z7422,Z2217,Z2217⟩,Z3353⟩,⟨⟨Z663,(R (R Z5095 u84 84) u112 112),Z663,Z663⟩,⟨(R u126 Z1533 126),Z6783,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2427 u45 45),(R Z7685 u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3572⟩,⟨⟨Z866,(R Z5296 u112 112),Z866,Z866⟩,⟨Z1750,Z6895,Z1750,Z1750⟩,Z2677,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26874 ok26874)
