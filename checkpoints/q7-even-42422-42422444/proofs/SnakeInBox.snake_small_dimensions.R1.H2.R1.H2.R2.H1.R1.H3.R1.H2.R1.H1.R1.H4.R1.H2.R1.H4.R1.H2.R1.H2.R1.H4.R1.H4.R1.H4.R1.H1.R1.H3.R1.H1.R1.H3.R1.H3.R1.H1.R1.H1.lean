import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109959619084312) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1035947769519194202) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 5534689831825006821388) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 109960827576452) (lf 13422362688) (lf 109960827576452) (lf 109960827576452)) (node (lf 132503030849709) (lf 1130488178931875862) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865737) (lf 855766397270605846) (lf 66526426865737) (lf 66526426865737)) (lf 3162395)) (node (node (lf 12013723795) (lf 9150503893848021368884) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 138000118366250) (lf 12416630964) (lf 12416630964)) (lf 130307497435301) (lf 3457381)) (node (node (lf 1286173) (lf 1080990361923141690) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 1130534363252768862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61030076833871) (lf 109960223064128))) (node (node (node (lf 1138823) (lf 819740897981153308) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 1130488177992351752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396716465226405969936) (lf 6051207673089068548108) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007261)) (node (node (lf 95118293082253) (lf 13422805064) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 1130494776270176282) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 8781505953182282924068) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 117110136283269) (lf 900819985864589366) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576148527) (lf 1130507972423172152) (lf 34638576148527) (lf 34638576148527)) (lf 135255904018658) (lf 3375481)) (node (node (lf 6375596059) (lf 116556688949312) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 666607517010395144) (lf 48933703852101) (lf 48933703852101)) (lf 1080995317913600174) (lf 1080981567373705302))) (node (node (node (lf 1409392645) (lf 1035913684658733084) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 134699302060040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544182333624451366932) (lf 6272631656766815633428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162371)) (node (node (lf 1695889) (lf 131956025983066) (lf 1695889) (lf 1695889)) (node (lf 34638441930775) (lf 1130496975964553252) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832738461) (lf 101160439038008) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 963857191810515078) (lf 9150611981338590085174) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592305) (lf 1130525565012131902) (lf 4362592305) (lf 4362592305)) (lf 1925227) (lf 126452897726488)) (node (node (lf 10604478608) (lf 954873080621727816) (lf 10604478608) (lf 10604478608)) (node (lf 50032947060803) (lf 765686710423339016) (lf 50032947060803) (lf 50032947060803)) (lf 811091) (lf 475160))) (node (node (node (lf 319495) (lf 12080627764) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 137998105182220) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 81370840350740) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 5435957257) (lf 1053936877918699564) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1130500274633703462) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 107757508804676) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 50029725442067) (lf 981894675969933370) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 138003608223814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726093) (lf 1138814)) (node (node (lf 10773132750418740527108) (lf 9150566957436944203852) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 8191237149027105013768) (lf 42336231399437) (lf 42336231399437)) (lf 1859795) (lf 100059450884120)))) (node (node (node (node (lf 155659) (lf 1053962166686400536) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 8855491124144743727206) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (lf 13872496543862660726840)) (node (node (lf 614411) (lf 15301640256) (lf 614411) (lf 614411)) (node (lf 1080961229026328720) (lf 1130500273559961622) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441764553) (lf 882787995034877974) (lf 119311441764553) (lf 119311441764553)) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 1053941277307781172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 1130525563669954602) (lf 34638576115755) (lf 34638576115755)) (lf 9003074083391570215076) (lf 3228009)) (node (node (lf 10537361557) (lf 131949851967546) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 6272523563778688778248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361578709332567638062) (lf 9060728896))) (node (node (node (lf 1204363) (lf 85770363158556) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1130500272620437512) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 7453160222693544607756) (lf 14430150867) (lf 14430150867)) (lf 1810621)) (node (node (lf 7527046280383705464964) (lf 13691240524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112755220) (lf 1130504671874973722) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956933029675162) (lf 91264834388006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326257)) (node (node (lf 7822230220957683957892) (lf 981884780365217846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823216672815) (lf 1130514569493037112) (lf 69823216672815) (lf 69823216672815)) (lf 135255904018598) (lf 3416479)) (node (node (lf 1302683) (lf 119855223881792) (lf 1302683) (lf 1302683)) (node (lf 57729259970569) (lf 675614715594063880) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 1080983766665396314))) (node (node (node (lf 10000343173) (lf 11543248940) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1130484879725854732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 7231952420594004721684) (lf 119311307530389) (lf 119311307530389)) (lf 3285391)) (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 1130507971080994852) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451359) (lf 101162049732664) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 13745439023113) (lf 1080963974583681078) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570617411) (lf 134703328313412) (lf 5570617411) (lf 5570617411)) (lf 1630361895557480490) (lf 810733704162213916)) (node (node (lf 2886000675) (lf 1026930674659786824) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 828737103596027912) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023669) (lf 14362001432))) (node (node (node (lf 1368199) (lf 112162400469046) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1130485979774369812) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 81370840432660) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 11879456909) (lf 94566456229932) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 137999849930790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 972885277557784644) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 1035940071326974010) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 138002265931850) (lf 117111747322053) (lf 117111747322053)) (lf 16175177901) (lf 1035926879402246196)) (node (node (lf 125905692565637) (lf 9150548947436481200212) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 972852292208869384) (lf 112713566560397) (lf 112713566560397)) (lf 2040053) (lf 100064014286872)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 1117019159881777254) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 7231790286609372577804) (lf 16040714443) (lf 16040714443)) (lf 1121531563521802424)) (node (node (lf 1663115) (lf 16643981376) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 137998776188950) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043081) (lf 882787997316579350) (lf 136903762043081) (lf 136903762043081)) (lf 3178789)) (node (node (lf 46732801155093) (lf 954863182198292534) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 1130507971886301232) (lf 12685058221) (lf 12685058221)) (lf 61029942616103) (lf 3309935)) (node (node (lf 121506572230797) (lf 963880277192015936) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 7453115184498247565320) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090831) (lf 963882479503720524))) (node (node (node (lf 1597587) (lf 8412634117704157593628) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 1103489669972656136) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 7453313345080875483148) (lf 14698602707) (lf 14698602707)) (lf 8523604031)) (node (node (lf 385055) (lf 131955623329876) (lf 385055) (lf 385055)) (node (lf 103916265447573) (lf 1130514567479771162) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853205) (lf 8781505956480817807402) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 47830836387863) (lf 1116992771199598646) (lf 47830836387863) (lf 47830836387863)) (node (lf 96114251522628260181950494) (lf 1130525564609478712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 57731273498697) (lf 98965375057944)) (node (node (lf 10671579287) (lf 126452293746752) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 8191047997842755108872) (lf 57730333745161) (lf 57730333745161)) (lf 7584161873) (lf 126452293746699))) (node (node (node (lf 11074117765) (lf 128654404042796) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1130494775330652172) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 7969849205141493235732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 1695903) (lf 15436071014) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 1103492970386636836) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070935) (lf 882809987549134910) (lf 14967070935) (lf 14967070935)) (lf 3457353)) (node (node (lf 48929945346057) (lf 117653516058682) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 1130522266879852612) (lf 15235326147) (lf 15235326147)) (lf 131407411765419) (lf 1035913685262712860)) (node (node (lf 15235063971) (lf 8855491107652069310536) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 855758701360300040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007219) (lf 16107044888))) (node (node (node (lf 9739988966106397196292) (lf 126456051843126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 1130500273425743892) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176150) (lf 6493992586751244533782) (lf 999917878962176150) (lf 999917878962176150)) (lf 3178773)) (node (node (lf 1204243) (lf 1080958477025542188) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1130525563401519142) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504007363) (lf 122052099571782) (lf 15504007363) (lf 15504007363)) (lf 3359063)) (node (node (lf 85232590957989897410068490) (lf 981902372551442490) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167502018) (lf 138003205521488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8855504637150434525356) (lf 116557292929082)) (node (node (lf 1026915284114751620) (lf 9150639019429028773972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 909801896888844296) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543) (lf 109955995140120)))) (node (node (node (node (lf 1138821) (lf 116558702215196) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1117024657439916144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 7969660049559096819724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056429)) (node (node (lf 81000833945388945089052676) (lf 117661166649416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 137998776467478) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 909809593470238742) (lf 16711885001) (lf 16711885001)) (lf 3260711)) (node (node (lf 99516339626131) (lf 1035927976698921014) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1130525564072607792) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 3391859)) (node (node (lf 8117414155484147122316) (lf 1117002666804314176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 6789068426640514777096) (lf 44535120453641) (lf 44535120453641)) (lf 131407411994831) (lf 1035944471588290644))) (node (node (node (lf 872488965) (lf 9150566931048665137180) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 134699301863432) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 1071933684510949388) (lf 1744981) (lf 1744981)) (lf 1040449)) (node (node (lf 1187979) (lf 136353804124246) (lf 1187979) (lf 1187979)) (node (lf 9002857884217955877012) (lf 137999044902938) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810637) (lf 96764003139632) (lf 1810637) (lf 1810637)) (lf 3277119)) (node (node (lf 84023517546404981246148614) (lf 954863185017077814) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819218590) (lf 138001460543550) (lf 12819218590) (lf 12819218590)) (lf 66527500738633) (lf 112159246352408)) (node (node (lf 14966579351) (lf 136347898544192) (lf 14966579351) (lf 14966579351)) (node (lf 118760746287240) (lf 747672310303211528) (lf 118760746287240) (lf 118760746287240)) (lf 16175186156) (lf 819740897712504856))) (node (node (node (lf 13221798021) (lf 12080119860) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1130507969470382092) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 7969876226739257507860) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 1140957193) (lf 16644030584) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1103503965503078436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 972881979022901310) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 48932092846089) (lf 128649974513722) (lf 48932092846089) (lf 48932092846089)) (node (lf 55530505183301) (lf 138002265882694) (lf 55530505183301) (lf 55530505183301)) (lf 9224435015574619766954) (lf 14228217940)) (node (node (lf 12013887651) (lf 1117002667207360584) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 882780298453483528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023603) (lf 900818886352863256))) (node (node (node (lf 79174032212100) (lf 14630469690) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 1130514567077117972) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 7010591492808599076886) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227927)) (node (node (lf 10134659219) (lf 98964502741044) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 1103483075184492586) (lf 66524279119897) (lf 66524279119897)) (node (lf 57731139018789) (lf 118754235842640) (lf 57731139018789) (lf 57731139018789)) (lf 3293535)) (node (node (lf 8043492070650799079562) (lf 1080983764853276730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 138004682096720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856929871) (lf 128652189450298)) (node (node (lf 10846928735012479320070) (lf 1035945570495938646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 74773770665992) (lf 1695823) (lf 1695823)) (lf 7986667575) (lf 918844280247222296))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015256) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8855491117547673960538) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 106507) (lf 14227767360) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 1130493676490096662) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972287513) (lf 855766397941694486) (lf 48933972287513) (lf 48933972287513)) (lf 3195163)) (node (node (lf 14161207443) (lf 9150539922645040398388) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 1130514568553513002) (lf 136351858475188) (lf 136351858475188)) (lf 1099008066820260036) (lf 3506533)) (node (node (lf 15944730714125) (lf 126452293746746) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 138004682096744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324303) (lf 117656804573248))) (node (node (node (lf 1204359) (lf 819740898383806492) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 1130493675550572552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 6272568601973985820684) (lf 5839167571) (lf 5839167571)) (lf 2007229)) (node (node (lf 112711552966797) (lf 116561923440716) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869924) (lf 1130496975293464602) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610245001371) (lf 828753595599355942) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 954848892909928580) (lf 918834384642506806) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 1103489673193881656) (lf 69823216705591) (lf 69823216705591)) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 4228112407) (lf 117656200593472) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 7969660047360073564168) (lf 57729796874309) (lf 57729796874309)) (lf 1080995317645164718) (lf 1117010364392734806))) (node (node (node (lf 2483134469) (lf 1053928083168247836) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 137997836943368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531270608053633044) (lf 6493992585651732906004) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075)) (node (node (lf 1302667) (lf 14630764634) (lf 1302667) (lf 1302667)) (node (lf 31339772698647) (lf 1130500274499485732) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 101162049650744) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 1026920779055136822) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 138001460822078) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 131950455947288)) (node (node (lf 1335331) (lf 9150566955237920948296) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 792708305905909768) (lf 58829979623499) (lf 58829979623499)) (lf 811059) (lf 524312))) (node (node (node (lf 581639) (lf 12214288438) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1130522263121756172) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1071938082557181972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326221)) (node (node (lf 5436219409) (lf 94566456180780) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 1103483074916057126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 972885277557702724) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 50031738724379) (lf 1035937872303685690) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 16442523718) (lf 112713432342723) (lf 112713432342723)) (lf 15906726061) (lf 954862086377865268)) (node (node (lf 99517413499043) (lf 9150611993433217990732) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 882780300735184904) (lf 44535388872717) (lf 44535388872717)) (lf 1859763) (lf 100059853537304)))) (node (node (node (node (lf 286731) (lf 1117012562409111576) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 9150639029324633423974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 6493920523659648335884) (lf 7449731143) (lf 7449731143)) (lf 136905775325369)) (node (node (lf 1155211) (lf 15435874368) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 1103483073842315286) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 7453367393773962166294) (lf 136903762043093) (lf 136903762043093)) (lf 3326235)) (node (node (lf 1220629) (lf 100059853570102) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 138000118644778) (lf 34638576115739) (lf 34638576115739)) (lf 1099008066820014244) (lf 3309929)) (node (node (lf 10537361549) (lf 136347898544186) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (lf 110621361578709332299202606) (lf 963880280480464968))) (node (node (node (lf 1335435) (lf 900805692213428252) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1103483072902791176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 675616915288408076) (lf 14698586323) (lf 14698586323)) (lf 1126034063100707004)) (node (node (lf 7527046286980976582794) (lf 117661971955796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 1130507970409906202) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 91266445000742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 954862087519248516) (lf 1026920777310011446) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96111964126363120197550110) (lf 134702523088952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 1302679) (lf 125352782102592) (lf 1302679) (lf 1302679)) (node (lf 57730333810761) (lf 675614716265152520) (lf 57730333810761) (lf 57730333810761)) (lf 7584211025) (lf 119855223881735))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1130485979237498892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237829) (lf 828743699994705940) (lf 121510599237829) (lf 121510599237829)) (lf 3318163)) (node (node (lf 1433735) (lf 15301853284) (lf 1433735) (lf 1433735)) (node (lf 93696104730989123407855638) (lf 1130511269615927332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12913148743045081579550) (lf 882809985267433534) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 31337759301653) (lf 1116992771602710582) (lf 31337759301653) (lf 31337759301653)) (node (lf 6644359235) (lf 138001863196740) (lf 6644359235) (lf 6644359235)) (lf 130307900137643) (lf 954848891969896476)) (node (node (lf 11208532131) (lf 8634112164368642523208) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 828737105206640648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056437) (lf 15301640216))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1103472078591655956) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 7010456384819777716246) (lf 122609976631447) (lf 122609976631447)) (lf 3260687)) (node (node (lf 1187977) (lf 900814491930394668) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 1130514568285077542) (lf 1515577) (lf 1515577)) (node (lf 15369789635) (lf 999906875724660804) (lf 15369789635) (lf 15369789635)) (lf 3473749)) (node (node (lf 85232590831888008332066826) (lf 1053954470104891450) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 1130525565817438282) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 98965107228724)) (node (node (lf 125906229436549) (lf 9150566961834990714964) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886822541) (lf 999873890375745544) (lf 130305886822541) (lf 130305886822541)) (lf 2007269) (lf 4295442456)))) (node (node (node (node (lf 548899) (lf 10469457948) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 9150666053121420951658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 666609715362562060) (lf 16040845519) (lf 16040845519)) (lf 136905573990584)) (node (node (lf 1155085) (lf 1032256) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1130514567211335702) (lf 3959857203) (lf 3959857203)) (node (lf 14564368585) (lf 82468741365782) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 46732801187861) (lf 963870381587251254) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 138000521019440) (lf 12685058205) (lf 12685058205)) (lf 57731273252903) (lf 3342703)) (node (node (lf 10537312397) (lf 981894675969933376) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 630578719991365640) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 981896878281670732))) (node (node (node (lf 1597603) (lf 9150503880653881835548) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 134699301781512) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 828739302619283468) (lf 14430134419) (lf 14430134419)) (lf 69826438225983)) (node (node (lf 647199) (lf 136353669906516) (lf 647199) (lf 647199)) (node (lf 101716973625493) (lf 137999044706330) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 7969849220534656024624) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 47832447000599) (lf 900819989488533558) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015575691422) (lf 134702523285560) (lf 105015575691422) (lf 105015575691422)) (lf 62129454243913) (lf 100064618266648)) (node (node (lf 12819095707) (lf 1080992560946430016) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485877828) (lf 6272631650169745866760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129454063665) (lf 128652189614186))) (node (node (node (lf 13221601413) (lf 136350985551916) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1130496974353940492) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 882786895523250196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 1695919) (lf 131957099724906) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1130514568150859812) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070927) (lf 104458973921342) (lf 14967070927) (lf 14967070927)) (lf 3162443)) (node (node (lf 31337759285257) (lf 119852807749690) (lf 31337759285257) (lf 31337759285257)) (node (lf 15235375299) (lf 1130525565414785092) (lf 15235375299) (lf 15235375299)) (lf 129207851638955) (lf 12214255627)) (node (node (lf 11476983971) (lf 9150639012831959007304) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 7969849198544423469064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056439) (lf 16643981336))) (node (node (node (lf 79791760533807327459983364) (lf 136351656640566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1103483073708097556) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 747680006213517334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195157)) (node (node (lf 1543675923) (lf 7379517383576880857140) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 137999850209318) (lf 35737953558553) (lf 35737953558553)) (node (lf 15504007331) (lf 6979977286) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 87421711769747) (lf 117656200593466) (lf 87421711769747) (lf 87421711769747)) (node (lf 7822338331541218279556) (lf 138003608223824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1957999) (lf 117656804573242)) (node (node (lf 1026919682161262724) (lf 8634058128869695373398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970472097464460) (lf 909801898499457032) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8523800663) (lf 112155286831128)))) (node (node (node (node (lf 1204357) (lf 10470015004) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 1130480481410842632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901283135817486237712) (lf 8191020978444014092300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056413)) (node (node (lf 81000834017446539126980612) (lf 125357748158536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1130534358420930582) (lf 12148170899) (lf 12148170899)) (node (lf 1117012018962530504) (lf 82470352060438) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3309863)) (node (node (lf 117110136283283) (lf 1053942375476838454) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 138000521297968) (lf 35738356244535) (lf 35738356244535)) (lf 108203214782563847118798886) (lf 3473779)) (node (node (lf 1302559) (lf 109959619084352) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 7010429355525432049672) (lf 57730333745223) (lf 57730333745223)) (lf 131407411994799) (lf 981902375571374166))) (node (node (node (lf 1409359877) (lf 9150611967044938924060) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 137997836746760) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 7010438369321756573716) (lf 48933972254741) (lf 48933972254741)) (lf 991345)) (node (node (lf 1187975) (lf 14362329174) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424645268) (lf 1130534358689366042) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810589) (lf 855785088968278072) (lf 1810589) (lf 1810589)) (lf 3309887)) (node (node (lf 84023517546408279848181766) (lf 8043744286519220420662) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015575691422) (lf 1130514569895690302) (lf 105015575691422) (lf 105015575691422)) (lf 66528037642313) (lf 116557292929048)) (node (node (lf 14966841503) (lf 9150503904843137646664) (lf 14966841503) (lf 14966841503)) (node (lf 13490487432) (lf 747672311913824264) (lf 13490487432) (lf 13490487432)) (lf 132507124990128) (lf 1116978477548142616))) (node (node (node (lf 1105927) (lf 109963242962996) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1130511268005314572) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 882786897804951572) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 3288473613) (lf 819749698637578284) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1130525563267301412) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 104460584615998) (lf 1827033) (lf 1827033)) (lf 3342667)) (node (node (lf 1269787) (lf 136347495432250) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 16442327110) (lf 55531042054213) (lf 55531042054213)) (lf 9224444022773874507946) (lf 14362402902)) (node (node (lf 15235113123) (lf 8412670172889455689804) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 7453367386077380771848) (lf 1679437) (lf 1679437)) (lf 2056419) (lf 918833285130780696))) (node (node (node (lf 900799099506311300) (lf 15435874362) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 137998642053140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 828744800177422358) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 10403094675) (lf 7527172400960118521908) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 1130504672948715562) (lf 66524816023577) (lf 66524816023577)) (node (lf 1603338648727339076) (lf 122052770775120) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 981871590655615114) (lf 119855223881786) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172896167501956) (lf 1130525566756962392) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826572574823) (lf 131948912001031)) (node (node (lf 10847144907794593103878) (lf 9150612001129799385178) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 972852293282758664) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 981894675969933336))))) (node (node (node (node (node (lf 286725) (lf 1117004865827602456) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 1053962168028708954) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 221195) (lf 14362001472) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 1130494776001740822) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865689) (lf 7969849206241004863510) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 12013756563) (lf 9150566944242804670516) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 138000118448170) (lf 16644513974) (lf 16644513974)) (lf 1099008066820260004) (lf 3539301)) (node (node (lf 156132597514260) (lf 1080992560946430010) (lf 156132597514260) (lf 156132597514260)) (node (lf 98531217821732469624815622) (lf 5460866824533992112136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826438291535) (lf 126452897726528))) (node (node (node (lf 1335431) (lf 819740902544556060) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1130494775062216712) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 6493929530858903093260) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 6346382602072256233604) (lf 119860458373196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869908) (lf 1130500273828397082) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120410684874907) (lf 855775193363628070) (lf 120410684874907) (lf 120410684874907)) (lf 3178801)) (node (node (lf 954862087519248530) (lf 954863182198341686) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823216705583) (lf 134702523007032) (lf 69823216705583) (lf 69823216705583)) (lf 130857387704486) (lf 3187075)) (node (node (lf 6375596055) (lf 1035947767908483136) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 666607518621007880) (lf 44535120437257) (lf 44535120437257)) (lf 1076488969238724782) (lf 117656200593419))) (node (node (node (lf 4630814725) (lf 1080949680932519964) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1130534357481406472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531272257522401300) (lf 6494019607249497178132) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139)) (node (node (lf 1433739) (lf 126459138850916) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 1103483074781839396) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451415) (lf 909828285167910968) (lf 69825364451415) (lf 69825364451415)) (lf 3162439)) (node (node (lf 963870386419851398) (lf 1035927978309894198) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 1103512763341062206) (lf 4765294659) (lf 4765294659)) (lf 58830516477995) (lf 136348502523928)) (node (node (lf 2617548835) (lf 981894678385999944) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 7010591485112017682440) (lf 58829979607107) (lf 58829979607107)) (lf 679987) (lf 13422362648))) (node (node (node (lf 1122439) (lf 12214337590) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1130525561656688652) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 909808493958610964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 9731940489) (lf 900814488306450476) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1130507971215212582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 999906875724578884) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 50031738740763) (lf 109959619084346) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 16845176902) (lf 125907840311491) (lf 125907840311491)) (lf 16175177957) (lf 963869285364187188)) (node (node (lf 125906229436579) (lf 1026932873683042380) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104516) (lf 909801896486158344) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1728691) (lf 900819985864507416)))) (node (node (node (node (lf 548875) (lf 131949851967512) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 9150666050922397696102) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 6789068428839538032652) (lf 7449862223) (lf 7449862223)) (lf 136905708437720)) (node (node (lf 1269899) (lf 15704342592) (lf 1269899) (lf 1269899)) (node (lf 131953275027600) (lf 1130507970141470742) (lf 131953275027600) (lf 131953275027600)) (node (lf 14564384969) (lf 882787995705966614) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 29139004497941) (lf 900819985864540214) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 1130534359763107882) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 3457387)) (node (node (lf 12684861595) (lf 918844280247222336) (lf 12684861595) (lf 12684861595)) (node (lf 44535120453701) (lf 7231754255613330292744) (lf 44535120453701) (lf 44535120453701)) (lf 110621361574202983892762670) (lf 981894678989979720))) (node (node (node (lf 1597579) (lf 85770363207708) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1130504670667014152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 8781442889593360089100) (lf 14295916739) (lf 14295916739)) (lf 8523735135)) (node (node (lf 7527046286980775231620) (lf 125358553464916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 1130511268944838682) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 1071947978161831974) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473717)) (node (node (lf 1237015) (lf 1035927976698970166) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 1103500668310323256) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 62129454243941) (lf 9059893259)) (node (node (lf 1564831) (lf 1053968763756265536) (lf 1564831) (lf 1564831)) (node (lf 48933703852041) (lf 675614717875765256) (lf 48933703852041) (lf 48933703852041)) (lf 7584210993) (lf 119855828156506))) (node (node (node (lf 13221568645) (lf 119858310889516) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130488178260787212) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 828743700665794580) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 1695879) (lf 128658296356966) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 134701180829732) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913288357382577569822) (lf 882809985938522174) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293511)) (node (node (lf 48929945346069) (lf 109955995140154) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 134703328395332) (lf 13624713411) (lf 13624713411)) (lf 131407411962059) (lf 954848892238331932)) (node (node (lf 11476967587) (lf 8855473093253559795784) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 7231979435594699227144) (lf 129207314784459) (lf 129207314784459)) (lf 2007267) (lf 15435874328))) (node (node (node (lf 40133852209157) (lf 117659958689846) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226795) (lf 1130494775867523092) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 8191048005539336503318) (lf 135804653068439) (lf 135804653068439)) (lf 3293455)) (node (node (lf 11879456905) (lf 8043699245025388494892) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558581) (lf 137999850012710) (lf 35737953558581) (lf 35737953558581)) (node (lf 15369789603) (lf 107759119499332) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 85232590957989897477251082) (lf 112158642372666) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311429) (lf 138002266128458) (lf 125907840311429) (lf 125907840311429)) (lf 15906676909) (lf 100064618348598)) (node (node (lf 810742502000967812) (lf 9150611997831264501844) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472097464516) (lf 74773770584072) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007253) (lf 119852807700504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469507100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1080992561886003306) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783569098) (lf 7453151215494289850380) (lf 130856783569098) (lf 130856783569098)) (lf 2056427)) (node (node (lf 42334217805837) (lf 112163608428616) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 137998776270870) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 82470351978518) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 83417800140907063963435012) (lf 981884780365168694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992669) (lf 1130514568956166192) (lf 12684992669) (lf 12684992669)) (lf 61029808365639) (lf 3482023)) (node (node (lf 12684861589) (lf 1026930672914726976) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852103) (lf 630578721601978376) (lf 48933703852103) (lf 48933703852103)) (lf 132507192058063) (lf 963886877550231636))) (node (node (node (lf 7158066364012550996100) (lf 9150539909450900865052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 137997836664840) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 7231979437793722482700) (lf 14698569875) (lf 14698569875)) (lf 1040505)) (node (node (lf 647215) (lf 14228111444) (lf 647215) (lf 647215)) (node (lf 9002857885867424759972) (lf 1130522264061280282) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853149) (lf 8781505959779352690736) (lf 14832853149) (lf 14832853149)) (lf 3277113)) (node (node (lf 84022336846697872777953286) (lf 918834387998048310) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819284142) (lf 1130534360702631992) (lf 12819284142) (lf 12819284142)) (lf 66528037642341) (lf 9060220952)) (node (node (lf 14966579355) (lf 128651317035072) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 6493992579054663139336) (lf 119310502109321) (lf 119310502109321)) (lf 7583965233) (lf 131949851967495))) (node (node (node (lf 11074183301) (lf 11543756844) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1130500272888872972) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 7453367392674450538516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 7600842271574581133446) (lf 15704506474) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 134701180911652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1004422578034032798) (lf 104460584534078) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195211)) (node (node (lf 48929945329673) (lf 125351036977210) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 134703328591940) (lf 1613893) (lf 1613893)) (lf 9224444023324234498250) (lf 1138752)) (node (node (lf 12013854883) (lf 1053952272424058952) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478226456714) (lf 855758702970912776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023651) (lf 1032216))) (node (node (node (lf 9740205138888510980100) (lf 12214845494) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 1130507970007253012) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068054) (lf 6494019608349008805910) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162391)) (node (node (lf 1812111379) (lf 918833285130879028) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 1130534359494672422) (lf 35737953542169) (lf 35737953542169)) (node (lf 8634112179769926238370) (lf 118754235842630) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211615)) (node (node (lf 120407194837147) (lf 1035947767908483130) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412634141899923931268) (lf 16442523728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856929895) (lf 119856096297018)) (node (node (lf 1026919682631049348) (lf 9150566962934502342742) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854107422429315212) (lf 972852292208951304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679) (lf 131948912050200)))) (node (node (node (node (lf 1335429) (lf 7527046286976412385308) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1130484879457419272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226540220432) (lf 666609717644263436) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056381)) (node (node (lf 81000834017453136398098442) (lf 126457259802696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 1103472078994309146) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8191210137324945391642) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 99516339626117) (lf 1116992771199549494) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956091) (lf 1130534360165761072) (lf 69823350956091) (lf 69823350956091)) (lf 131407143526567) (lf 3506547)) (node (node (lf 2080595991) (lf 1026932871938015296) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 7231790284410349322248) (lf 48933166964745) (lf 48933166964745)) (lf 1080995317913796814) (lf 1035945571099918422))) (node (node (node (lf 2483101701) (lf 8634112140179386712092) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1130522262853320712) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 675621312663830548) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 991297)) (node (node (lf 1302673) (lf 126458467762266) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 7453367412465659838520) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 963870384271835190) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 138001460625470) (lf 105015575691422) (lf 105015575691422)) (lf 13282160193960349040712) (lf 116557561364504)) (node (node (lf 1302685) (lf 918844283602698312) (lf 1302685) (lf 1302685)) (node (lf 14497161352) (lf 6494019600652427411464) (lf 14497161352) (lf 14497161352)) (lf 16175186096) (lf 12080021528))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 137998105100300) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 81369229738004) (lf 52232641470535) (lf 52232641470535)) (lf 3195149)) (node (node (lf 5435957261) (lf 918828887084318764) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 1130534359360454692) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810649) (lf 1071961172301447230) (lf 1810649) (lf 1810649)) (lf 3457357)) (node (node (lf 32437673631771) (lf 8456241210) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042086981) (lf 16844980294) (lf 55531042086981) (lf 55531042086981)) (lf 16175177963) (lf 15435874315)) (node (node (lf 1351717) (lf 9150539935839179931724) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 882780299124572168) (lf 44535388921925) (lf 44535388921925)) (lf 2056403) (lf 1116991671687872536))) (node (node (node (lf 900799099506311300) (lf 15704342586) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 1130525562193559572) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603545) (lf 7969822184643240591382) (lf 48934106603545) (lf 48934106603545)) (lf 3293463)) (node (node (lf 14161191059) (lf 9150485879449511854132) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242404376) (lf 1130507971483648042) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 1603336999258325028) (lf 3342687)) (node (node (lf 981870491076804746) (lf 125352782102586) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687899719) (lf 1130534362850115672) (lf 56630687899719) (lf 56630687899719)) (lf 69826572574767) (lf 9060728890)) (node (node (lf 10847144912193109417990) (lf 8634112174264247173210) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 999873891047030792) (lf 5436465223) (lf 5436465223)) (lf 16712130775) (lf 1080973869248479256))))) (node (node (node (node (node (lf 548869) (lf 1117009263874179096) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 1080983765792981082) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 66527500640313)) (node (node (lf 352267) (lf 14630469696) (lf 352267) (lf 352267)) (node (lf 131953275027628) (lf 1130496975025029142) (lf 131953275027628) (lf 131953275027628)) (node (lf 14564384981) (lf 8191210135125922136086) (lf 14564384981) (lf 14564384981)) (lf 3277083)) (node (node (lf 14161240211) (lf 9150620987438333214772) (lf 14161240211) (lf 14161240211)) (node (lf 16644513972) (lf 1130522265135022122) (lf 16644513972) (lf 16644513972)) (lf 1099004218327990436) (lf 3408231)) (node (node (lf 156132597465100) (lf 128651317035066) (lf 156132597465100) (lf 156132597465100)) (node (lf 98531217821735768226848774) (lf 6051162634893771505672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 110620845065368920025317422) (lf 136348502523968))) (node (node (node (lf 1597575) (lf 85766202408988) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1130496974085505032) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7231799293808627335180) (lf 6107619411) (lf 6107619411)) (lf 1941693)) (node (node (lf 7526974222789667537028) (lf 125358016593996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 1103483074110750746) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675210) (lf 8781505954281794551846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309873)) (node (node (lf 954862087049461892) (lf 963870381587300406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705567) (lf 138001057890360) (lf 69823216705567) (lf 69823216705567)) (lf 135255434215590) (lf 3219847)) (node (node (lf 6375858207) (lf 1053962166686400576) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 7010438362724686807048) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 1035947770123173978))) (node (node (node (lf 9463472261) (lf 11543199788) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1103463281961631756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 7010591491709087449108) (lf 119311307530437) (lf 119311307530437)) (lf 3252619)) (node (node (lf 1695883) (lf 131956697071716) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1103486373316771876) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 972878680488017976) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 1053942376819408950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 1130534361105285182) (lf 5033746499) (lf 5033746499)) (lf 1630363545429098570) (lf 9060728856)) (node (node (lf 2885984291) (lf 9150611991234194735176) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 828737102924939272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1666396739890462770) (lf 14227767320))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1130534357749841932) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 972858889278717972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 1187981) (lf 1080958476085624876) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 1130511269750145062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 107759119417412) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 50031738707987) (lf 981896874993221690) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 138004682096710) (lf 125908377182403) (lf 125908377182403)) (lf 16175177933) (lf 981883683873701940)) (node (node (lf 125906229502117) (lf 1080976069211586636) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 74772159971336) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056518695862450) (lf 954863182198259736)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1080990362862747750) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 7010429357724455305228) (lf 14966972619) (lf 14966972619)) (lf 136905708437688)) (node (node (lf 1400971) (lf 16107044928) (lf 1400971) (lf 1400971)) (node (lf 131953275011216) (lf 1130511268676403222) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711885015) (lf 7969876227838769135638) (lf 16711885015) (lf 16711885015)) (lf 3522845)) (node (node (lf 46731190542357) (lf 918834384642457654) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 1103483075587145776) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029942616135) (lf 3285391)) (node (node (lf 86322065875085) (lf 954873077803057216) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 630578719320277000) (lf 48933166964805) (lf 48933166964805)) (lf 132507192090855) (lf 109960223506504))) (node (node (node (lf 1335443) (lf 9150485866255372320796) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1130507969201946632) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7231952416195958210572) (lf 14295916691) (lf 14295916691)) (lf 8523735103)) (node (node (lf 253969) (lf 126458065109076) (lf 253969) (lf 253969)) (node (lf 103916265447589) (lf 137999044624410) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810651) (lf 7231979454286396899370) (lf 1810651) (lf 1810651)) (lf 3506485)) (node (node (lf 47830433718291) (lf 1053942375476887606) (lf 47830433718291) (lf 47830433718291)) (node (lf 96114251527134608588390430) (lf 1103503966845255736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 66527500755045) (lf 85771235328024)) (node (node (lf 1826975) (lf 1080990361923141696) (lf 1826975) (lf 1826975)) (node (lf 57729796874249) (lf 693629114103578632) (lf 57729796874249) (lf 57729796874249)) (lf 62129856716849) (lf 119856096591962))) (node (node (node (lf 10000375941) (lf 126455380754476) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1130493675819008012) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 855765298430066708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 137999715713060) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658223678075989245982) (lf 7969876249829001691198) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342663)) (node (node (lf 31337759301641) (lf 116553870213178) (lf 31337759301641) (lf 31337759301641)) (node (lf 14161584323) (lf 138001863278660) (lf 14161584323) (lf 14161584323)) (lf 131407411962027) (lf 963856091224653852)) (node (node (lf 12013838499) (lf 1035937873914544200) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456770) (lf 855758700689211400) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2007251) (lf 15704342552))) (node (node (node (lf 40133852274697) (lf 119858981978166) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452267) (lf 1130496974890811412) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101266) (lf 6272631657866327261206) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326223)) (node (node (lf 1450129) (lf 963864886713696300) (lf 1450129) (lf 1450129)) (node (lf 31339772813337) (lf 1130522264866586662) (lf 31339772813337) (lf 31339772813337)) (node (lf 15772475619) (lf 118753162035270) (lf 15772475619) (lf 15772475619)) (lf 3539285)) (node (node (lf 85232590957988797898440714) (lf 116556688949306) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 125908377182341) (lf 1130534361910591562) (lf 125908377182341) (lf 125908377182341)) (lf 15906480301) (lf 112159514787898)) (node (node (lf 1026919682631049378) (lf 9150621005030519259220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 990904631520952460) (lf 1071931485487415304) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007221) (lf 8456192024)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 1117021358905032810) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843418185) (lf 666609716033650700) (lf 62127843418185) (lf 62127843418185)) (lf 2056411)) (node (node (lf 80999653353768227677749252) (lf 116561655005256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1130525562327777302) (lf 12282405043) (lf 12282405043)) (node (lf 136903762026697) (lf 1071939182068809750) (lf 136903762026697) (lf 136903762026697)) (lf 3227943)) (node (node (lf 83418980732527781374738436) (lf 1026920777309962294) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915929829532) (lf 138000521101360) (lf 103915929829532) (lf 103915929829532)) (lf 65428391780423) (lf 3359091)) (node (node (lf 12684861581) (lf 1080973869248479296) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874311) (lf 5534689829625983565832) (lf 57729796874311) (lf 57729796874311)) (lf 132507192058031) (lf 981901276059746388))) (node (node (node (lf 1089541) (lf 8634058096983858167836) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1130514566271811592) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043744303020015894674) (lf 1071933684510752780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040497)) (node (node (lf 81605370723245044590002182) (lf 119861129461846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9002857885867424759956) (lf 1130525562596212762) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810645) (lf 96762392526896) (lf 1810645) (lf 1810645)) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 9150539923744552026166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819284126) (lf 1130511271360757822) (lf 12819284126) (lf 12819284126)) (lf 62129454227529) (lf 109960223064088)) (node (node (lf 12819095703) (lf 131949851967552) (lf 12819095703) (lf 12819095703)) (node (lf 14497161412) (lf 747672309632122888) (lf 14497161412) (lf 14497161412)) (lf 132507192107185) (lf 10469212184))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1103483073171226636) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 882786896194338836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449)) (node (node (lf 1187857) (lf 16107159664) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 137999715794980) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967087321) (lf 1071961172301365310) (lf 14967087321) (lf 14967087321)) (lf 3244363)) (node (node (lf 48932092846101) (lf 126450682822714) (lf 48932092846101) (lf 48932092846101)) (node (lf 46734412161093) (lf 1130534361507938372) (lf 46734412161093) (lf 46734412161093)) (lf 9224444023324234498218) (lf 14228185172)) (node (node (lf 15235080355) (lf 1080973870188331080) (lf 15235080355) (lf 15235080355)) (node (lf 8634058123378647646346) (lf 8781505937789120135176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023635) (lf 819754091852234776))) (node (node (node (lf 9740205143287027277830) (lf 524346) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 137998641971220) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101206) (lf 792716004769005590) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3211543)) (node (node (lf 1812127763) (lf 1053941275965259828) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023605) (lf 1130500274902138922) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876069) (lf 122052770775110) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 711654513434574986) (lf 1053962166686400570) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670170696942895236) (lf 16845176912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574827) (lf 126452897726522)) (node (node (lf 1368103) (lf 981902374967394390) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 999873890375827464) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986798647) (lf 8456241176)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438154) (lf 1130485978969063432) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396716465226540187664) (lf 8781316788803793485836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007277)) (node (node (lf 81000834017453136196747268) (lf 131954818023496) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1130493676758532122) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 7231979450987862016036) (lf 52232909905947) (lf 52232909905947)) (lf 3195179)) (node (node (lf 117110136348821) (lf 100064014319670) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956087) (lf 1103486374658949176) (lf 69823350956087) (lf 69823350956087)) (lf 135805726941351) (lf 3252619)) (node (node (lf 4228112411) (lf 1117004865827602496) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 666607516339306504) (lf 57729259986953) (lf 57729259986953)) (lf 1080995317913796782) (lf 1035945568885194763))) (node (node (node (lf 4630585349) (lf 8855473069064303984668) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 1130525561388253192) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531272257522515988) (lf 675621313334919188) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 925761)) (node (node (lf 1433745) (lf 128657491050586) (lf 1433745) (lf 1433745)) (node (lf 34638441930791) (lf 1103475378200330276) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832803997) (lf 882806687403638840) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 981884782781349942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356228145) (lf 1130522266477199422) (lf 35738356228145) (lf 35738356228145)) (lf 13282196226605860044872) (lf 117656804573208)) (node (node (lf 1286289) (lf 9150539933640156676168) (lf 1286289) (lf 1286289)) (node (lf 1663051) (lf 765686708141637640) (lf 1663051) (lf 1663051)) (lf 16175169712) (lf 12214255640))) (node (node (node (lf 188423) (lf 136351522422836) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1130514566540247052) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907527) (lf 972858889278636052) (lf 65427317907527) (lf 65427317907527)) (lf 3244301)) (node (node (lf 3288473609) (lf 981879282807029804) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1130496976098770982) (lf 135802505322647) (lf 135802505322647)) (node (lf 14899970264) (lf 1071961172301643838) (lf 14899970264) (lf 14899970264)) (lf 3178833)) (node (node (lf 50029859676187) (lf 963880277192015930) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926090784102505085681668) (lf 138003205521478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906726117) (lf 1106046)) (node (node (lf 55528894341157) (lf 954875279644983372) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 7969876220142187741192) (lf 44535388921869) (lf 44535388921869)) (lf 2056371) (lf 98964502642712))) (node (node (node (lf 109960827576454) (lf 1032250) (lf 109960827576454) (lf 109960827576454)) (node (lf 11216124835161333678096) (lf 1130534358286712852) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106505241) (lf 7231979443291280621590) (lf 48934106505241) (lf 48934106505241)) (lf 3326231)) (node (node (lf 10403111059) (lf 8412634130898297126964) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297269) (lf 1130511270018580522) (lf 136901614297269) (lf 136901614297269)) (lf 125909316706469) (lf 3514795)) (node (node (lf 981871590588432522) (lf 1053968763756265530) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687883331) (lf 138003608305758) (lf 56630687883331) (lf 56630687883331)) (lf 69826438324327) (lf 9329164346)) (node (node (lf 88859811120685952352403462) (lf 8855473103149164445786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1071931485487693832) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 1117002666804314136))))))
set_option maxRecDepth 524288 in
private def p28198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190e01c864b00ea07ec32780130c861b141c14ddd880e102c5ac4da78d9e193605b864d0cdd192e349869b0c86192c32786cd1b4d191e3238ddb8cd202da6eccd9b04aa185c6ce8aa316022c14513840b0b5e27fc4c081651baf02dc33286690c86191c32786c91b4f369c03a4dd5816e0e0c3348dd38e3e1b226e8c237043d373e030806315d1282604382550c2e18546e784010b5e28244ff8981041e09f435286430cca1a4c05b8dcb02ca2a826e7c61715da2d746e5840b0d36192c3668383070e0d1c22c8b69081e13526e6c1c30445372e0e481fa9b93064c0e04dc7868e11841c44dc5805e088a6e1c0610c2a07e46b181c315ee370613682229b7f150c1a384a1079535860468d609b7b19e409a4dbb81e203dc6bd8aa29adf03ac6b74db980be037c0a780b70cca19a432186470c9e19e46dbc071000604d26dac04900f136be0248d2c936f36bc05b49b38e3e19e24d7c615136e26cc2bf89ae9b6719e46d8c71f0cd136be3358dad9a5204d2353c64b0d4d36ae6d48ab7034a2a026d4c19d03422a5a6d3c007070536962ed85d31b4714841024da184aa357c02f80631521367e2a18a929b3b02140438aa29b37038c06f8a3a9b3309c46b94d978116064c6ab4d958e4a19d26c9c06900f1363e03880b71ab7356c3274d8d88c204f26c2c27100d20b4410146878e1e1a1a565c1ad01a921465658a2307262b3a427c61510a221542bf884e85a714341c4427784da0ce20b7c16f1b122c720b7c2d302de187430c8277048609b46b94d7584a2018405b86690c8e0cd434b82bd03f10b4e0d682d29ad335d43494d599ab22de2169c335057a36140b7823d163a363452280df00ba08dc586824f1ad20ce40e0827103262bd453f8d6300761a4c321864f1b1e01c459a814905a62a6a6c8c18b02f5363e06f805d0c9e07040c98a7f0076054c0384d8d9b0a01440328d6900f1362e39286929b0b05bc6c48d6c9aff1c9c3414d6d8c3a186430a82470496023c13682e69ad302f405f83388f9f092c173c1cd044505be0fa8b0d1ad2362458e822914ce039c0fa8b0d1b122c746b4822914ce022c1138add00a21f3c1738b35014a064c53f818b157635b40c0816e9adb01440a98d7e82df35a40fa8b0d1b122c741148a670116089c56e8051014a064c53f80a9049e06b404380f51b0a05bc54d805f033a35b409a86790c8e19a405b8d131a932dbc5bec3fb16f105be6c287cf1ad207d45868d89163a08a4533808b044e2b7402880a501520f6c12781ad05ce021c0b78d1316de12845c08b791a9211642348b7d16ce0fec1a3839500c60e0436286430dbe106c2d98b829a9306b430b84d501a60ce2689c3db0c2e0fa45b38b5716f2018c1fe8345071a1fec5c0840f09aa116468948098e4a1b123fdc3fd00c60684324c0b70cca190c36f841882df2c741148a67032629fc07a824f044e2b74028808702de2dbc1f48b6716ae2de403183fd071a19245c081a102d602dc3f6c6830db31c9c33346498c2e136c6a487fa82df2c741148a67032629fc07a83db010e185c30a8b7907f61fb436c86490d0e05bc10788088fdb021c30b83c9041e1fb26c4c1ad1b0f099c19c4d85835a0ce41338b1d01c62de26b6c1ad0f9e2cd415e82c3067a09c457a4d539ada19b20bdc617011a05ea173c5df0ba6019c03482e71aa51f3e3e78d729b0702f41424d8181ca01e26bdc1b31a891f3e19a80bf018a07d45868d6904ce2c741138add0452299c02880a504e22bd406787cf057a0b4c54d805103da00bc6a281931af535fe03c8a449afb19ec38786989af72aec07b819d00c229fc68f8a45029200ec06f8d79826a01c46bbc6751aeb1c9432747cf9ae6032c3e74d73835a0ce23e7c33505a62a6c6b481f5161a185405f8267163a089c1148add14ce0acc0288a7f00f229140a487c1041e1f3a6b8c7270ce535be025807883eb185404781f49a4f02446934d6d83f235ae325869a9ad3215431c88489acf011c03c4d658d3602dc325866c9ac3185c6b041f584da087a0f7c1ef003a07d26b1c1c903f1358607f817e9abf09ec6aec0b70d4a356e39286649ab3038c13d86a50c86199405b83fd16cd355e02780a49aab10245b34d538192032c19e4d5195ba353e0e582029a9b11340934d4b8c32176c2e5804b009a14226a4c3b91a8f03ac03c4d458c2e0cde046817e866b0cdc067833483af185413a85a501a20ce20eac1d503ae179a359c72b0d65350e212843e8e4712cc31542cb82660b2a374c7230dd1183e2f4860e9a8318942dc4d3f81de0a1269ec5e90c1934ee37386f18e561bc269cc423087934de00d803106e534d603280ed00f134ce6998bf5072e2fa2699c3ab17f20e6c5f34d3184fa34be34987250d490eae1d5839517d934b603280eb00f534ae3658d298e1e19ea0e7c1cf03a2179a693c40f07b1349607581ab038110de20980d481fb03f421b4d2389720fca690c3fb0839347e0758d1d80ca01e21dac0eb00ca0ed403d4d1b81f2048a68cc4b907ed184e24c86129a2f17a43094d158c2a261a689c3810832344636284778e4a1b7a238c4770bae11c2687ca37094228fa686c1eb03ca00d2685c4c1062a18aa684c4c10c55341e137821e9a0b074c10d4d03897218aa680c5e10bae149c2908273040533fe216842f006933f60e9826b0415) (q (ReplayFast.packedGroup 6 0x1bc4948163037a208a037c61700de245233ec1a91d522aac4a9812d0bbe174c17480cf035e3a9c434867d0e522d1c0688615135b033c4d3c5a50bb6174c293472983522aac0428d15025a066c067805d0c2e185412f840d135a256439481fb0d361bec33686cd016e3aac06c8b3b14b2128473c89a70a862bf24d6c25f00ba037c05b86650cd21c9438f86a50d2e09fc0fd85a70aea14344d648a59a5e09fa434c1a9019e3a940d788691ae62aaa434c0cf025a3a94753895301a2030c30d86170bbe174c30c86151d520ba433e886904a2095c4ac8afd044639e40198a5907b22cf41f98b3b07be128445248699a2a02140cd80d1019e017430a8b3d01c20ffc05b86690e3e1a5c43481fa9d57034406186170c2a0f6459c834308c210241c448698a1a16945a387298a222d0a38cc7290e32171a33ecd1501ee066c02e886903f21a6c37d867d027a118459c486981a2033c061861b0c2e186430a825104ae2c4457e82231cf200cc52c83d9167a0fcc59d83df10d13aa60678d729d4f35cc5a04ea592a604b42ef85d306320b1c1748ea48cc3021412e80cf0186017430a830d02c62c24111821f1cf2070c1128a6503f2036401c80970cc21a6a752c8751d470c7443149a983920c344aec2250425131e0d78ab680df03dc04284c3025a066c2e985dd123e131c2628e07122611cc24687e100de24324a9c12d0352034406780c30c2e177c2e986150bba2a846b981af05d22b945788953127e128457583d915d211e4019846104462b7c1868913063e25ca49fc617127e0c6c18f897a92a706bc57880cf025a35cc57285df0ba60ba40d48aa101a2030c30b861512ba2b7c111803307b22bac25089298c2e24a44d4832312a525760d78af1019e04b46b98ae503522a8430b85d30bba0c344ae8953098a11e44a84d15819e030c30a81c303923452750c50d0b493a7e5868e6b15b93a762d28b1c9d3709641278b109c5b00e401d8a511c5a29b274cc26116193a5e59d82c11651214606880c300ba01ac30b861515a60f645678343069a118442883809d2b39bc6a78ac085a7034406780c90186185c30a8b3b07b22ce4019834308c20b4c1054d4f819e03246a74d51857a033c0648d509d270e4c1c14e918a1a08126dbc5a7051935e602e8db70df61a6c0fc800f000a35e26dbc05d0cae19f46db4e8f881a35526d8cdb103f924fe30b893f063a2452746c0b7065e19ac38786b89d1708941424e899cf2292a743c4091521256658882c7151124be49789588d471bec35142e78c2a2b0c57b808f05cd3a1613485a49cff39fc55d4e6b839a39aa741c6c907013a0603381b908d2050273fc30d161939f61ec8b149cf71af43674e7981161854119821e9bd337a405b4e778cce02da3f6c30d016e1fb40b44e75816e107c23b86649ce709a42dc46738ce60452738caf7061a2c42737c08f1c9939b607482849cd71854047822f044136160e58d849cd3017406c809700e6399e705865e9ccb0c341094e5f81de397a731c0691c7d361e0d98d869cbf06a46a28023005e358404685df0ba6362472f82e89cc3021c1094e5f84ca0a3406a82050b2a39762ed85d30a41396e13282849cb3187430c861504960924484c263044523de484863911ed393630a8e4c9b6b01946da4e578d7a198a330c6fb0cc1395601c803d149a2a7c729c0e9047a0a126f8c08b01d208f46f84e519b122a92727c04b1a3d193632686e49c9b074c13582229c972a5c3198a9a9c9309941014e478732356e05b8d5b00e53916387866a9c73019471c4e4380ce03e4720c1ab027d38fe1328d4e911b185444688d49c7b19b405b4e3b95563584546488d8c72223271cc0491a8d38de14982a49b6b03b46da4d1584462bf2497c615125e38dc68a49b58b5e26124a3c0610c2a358c0fc8dcd154524be30a892f06360c8c4da492f8c2a251c18e892e9c6f0c7c48d4e358b4e167a719cb3b080e2d1a718c08d0c2a088410f802f019e35126b0c1b11ac138b604686171c5938be0468617007200ec52c8a751c5b03ec0c7817c9c57039c6cb46738ce61c9c328484f9c4205bc6cc884e9c532a8c2a18ab09a1f343c51044c982ca132455b4dbb8c3218542098e229b1b017c5848b011b7606946c64e27868e0052712c40915d135ee07d8d7a9aaf02f40618d569c4716fc2d04e2184ea35ca706c01b1a8d36b668f8ddf01d607022c2cdad00c219ac34c80b70b0a07fa36cc0b70db21a7a700ce0d1c02294a70fc38b083d35d60e48d749c3b023c13686150446070c6ba4e1b839214640ff4e1980c2358c0fe85191601385e6d88d629c2b1c7c34b4e13950e29bc5138e11829204d2707c0df01b6286a427c5db0ba6148c4274e0d845a08a45604e0b8e3e194a6ffc0611bfd38262a18aea9c0f017c05b8db30279381630b845908c213545784e0381c602da4d7c0d1067926b630a89ad135e15ec4da4e01844e293a6ffc03b00e137f65758dfb8a322d626fcc7270cb935766ae827c9bef0af46b14df5954214645574df381c62bb2316c62d140937c602880a49bdf1c9c34f4db19b621a5a6f6c0611b9537ae2bb8a009a632bac51b8dcb01be34c26f4c6650e4a196a6f3c0530151379604580470149378e30a89830aee25fa41fc61713fe26040b1883e9bc3019c03d8ddf8c3a186c02380490331) (ReplayFast.packedGroup 6 0x38fe2ee85d308f23aa4533862d1495355e7378e931be238fc7548a67057a18cc1984a5b8bba174c23c809303063aa453f862d14d1257606480cf017a066c03781a91cde3674169832906423a4c02e80b71d4a06ac0d78ec11d5a19a438f86c90cce1c9c34f80d10186186c30b86190c2a368c7628eb312ba3ad442882251aae296c75883f290a306a40378e6f1b3a084c10b81c715ba2b6c2a188509d8b0324067806f05a60c847378da3017a187430c80931d8709241424ec18bba174c23c8b0d150e18b45844ea586520c8403781a901a2033c06480c30c2e185475283d91d1a0d345564ebf8c66133275ec3db07a93aee1cc814900e53ae61ed84189d6f052409b495d950e292c5418d57038e257275ac0d1017a030c30b861507aa029c52f84a114c93ace0378e6f06423a4c19482d3035236740cd80bd019e032402b804f14a63ab452d4eb1869a0f626d1c5db0ba6072c6d14eaf817a033c1424ead80ba02dc334871f0d92199c393869f07260d141c1850d040a070c745ce8b04253aae00e82049d532a5c53e8a6501ee060c0b44ea788c22a4a752c06f1cde06a474ec88d1c522aea74cc54307953a560cd81ab035e2a1c58484610c6612842674e9384b23a62746c6690e3e1b241a1803300ba0e4c74883829d0f0af410143298642102c20481af17010c86190840907fa06bc5b9432181a2185406785a10b4e1694286806f035239bc6ce819b0186017430b8e8706422c2c5bb8259073202dc746866908361c7c1ed86c907aa0e0c1a38b6c86433a1c0688615019e16842d385a50a1a06a40378e6f1b3a066c061805d0c2e0e7c7468e9306420e1c1c1846106860d1c1ec81ab15250c866ce819b01a2030c30b86150d921b2c38f870f0cd219ec05b825915462c140d5841b150e0f6c07b846107aa04f45818329064212844bd4e9380ba030c068819b00de39bc0d48d9d019e18542d2850d1d0e0e7c74685a10b4e06bc20f8b729d1b185c30a86e30dca1c7c35e86c90cde0e0c05b8343068e0964744c3d916053a1e74381ad16853a1e0688615019e16842d385a50a1a01741cf8e7d035a2cf40d58a8d08c2375e6eb83869cfb06bc0d68b409baf1b146d0c7251aab1b7c20f4b1b9c161b8a169c2d3163606b45884b1b85a62c6c5898409035e2c6258dc2d316362c4a6a8c5430c5e261a6a7c259061a00440098171078a086258dc1a900de39bc6ce82d315ee09640cd805d016e19a438f86c901a2030c30b861516360e7c6a7838306860d1c73e4d4f81a2033c30a850d0a1e3a72394c033040518b6230863312e50b4e06880cf0c32185471182d2898f0e7c197c05d1bad0b4e0d4806f1cde367402e86170c2a3664547832f035e2aac5a38afd168206ac54680f70c5a0b4a197c72900de39bc6cc8a8f1aa23a1c0d7806f1b3239bc54787291aa206a46ce819b00ba02dc332866b0e4a1c3c35286b9065e18cc2638b09061a0cac15e8d4f1d122b6a197c1a900de39bc6ce8d99151e066c02e80b70cd61c3c35c81ab0e520cb41978a87061a2a02197c1a900de39bc6ce8d99151e066c02e80b70cd61c3c35c8729065e0af419686650e4a1a9432781ab1aa2187430c8d551d2a353c01e824304f601c470081491c5629ba6aac1a900de39bc6ce819b111a083c6d04d51835201bc7378d9d033601745868e7f035e2e046aa80b70cca19ac392870f0d4a1ae41958d511d13089c13d472980ba06a40378d991cde2a3c1a087289d0f103474348e3844e238a743c40b035e2d82394ce6f1b3a185c30a81af15562d1c57e8b4103562a3407b82d30a86128431c8a0485a7066c39480b70cd21c7c36482d3057a2ce46dec4611c0d359638f8dbc9a9337746a44d59968206e45464d2f8cca02da547ce9b04a62bf2037c1ab00dd254e1d7841e928f367455188a5839219f2434c399083d1ca62048b388d831b0412f826115c91b0657a825d168d195e30b8afd160618cc2508a0086bf1464749406f835e01bc0d4819b019e01745408a85152e021432b8e8706be2a1c3608a9b04be1ca433e80df01b23a2454447298a222a62360c06f03522a040d78a9701a218540678a851d0e195c042819b00ba169428686610cfa09746b98a8c8cfb35940fd435f80de06bc54b8e87150a195c0d48a81010a066c06880cf00ba185412b835f1536169428681fb0d361bec33680b70cc3038454a435f80de2a1412b81af152e3a1c0d48a810c2e18541af8a930c5b12842a1862c86bf195c0d48a81010a066c06880c300ba185c30a83d507b22a441ed8031003e0d0c1a68519151e00fc1c983830d8a1b1c36487250e4e1c7c36086450cd20d7c00a80b7087203d406c8a691496064c0914657819e030c30a81c30392088c543406f8bbe174c096895310d219f418c82e900de0b1c32b825d035e1ca458c89290cc2242a037c95310d219f4163812d0bbe174c18c82e90cae097402e80df114a01bc0d78b81010a09744a38b09061a218a4a3c19b01a2033c06186170c2a088c10f8033044a0f646af840716d501be02e825d058e037c4528657010a06a40cd80cf018601bc4a38633081a3a324a3c6151ab239fc112821e914b034406786150b4a168428685a7114a07f232bc25d0352033c06184c7128e1a6c37d866d0cae06a40cd805d15662ae407083ff075e02dc00080748e53))) (q (q (ReplayFast.packedGroup 6 0x379a56dc05d0c2a39341118af1039a09743308ada9d6b017420486471d693b2606f80d914a93ad602e86c90d2e0e0c1c98dcb15cd257e06f84090a26131a055c0ab04ea093406980c50942185c30a895f16722cec59e8ea987aa0f6c6ac495f815609cc134824d01a6031425081a1010a017430b861512be3aa41ea83d907b60d3475a850d0b3a169c7648b1716ba2d3c06f8409007e0e4c096c12d016d3b260d0808500ba03841ff8d59016e2d2c33283a50e4a3b1e36f841a9d6b06840428eb5162e2d745a780df08123b161c9832e9d6b0684042805d01c20ffc6ac88a515d13aa602e861516d22c5457580e107fe0724746c0b70cfa199428687250b3a1a94713c5a71aa70d0413f495f815609bc06581a112bd02ae037861b0c2e186430a8d530b4202ac04883d51c4e0f62055c6151aa6168405584a11676362430c85be9aa702ac75484a10342021403783f908222d6459d8d5316d20cf45b280e1057a03dc2308e07049e3a32754c4a100de3aa4725833915f93aa60378e9586722cea055c06f0c36185c30c86150156024420883d507b21684713c027069a3a5406a40ab9c4e096475484a103420084042805d0c2a2d945b480f701c20ffc05b86650cce19a439287270e3e1b7c341869f0d9205a47628b6907fe038406380cd01822d641cc8e890156084a713c4a10342021430b861502ce389c0488411004e0f62754c067004201bc30d86170c32185471382591d523ad274ace9507ed3ad625081a1010a017430a8b6901c20ffc05b86650e4a1b7c75a8ec58b42169c5ac8ec187fe03844344eb5810a12845b480e1034201741ff80b70cd21c7c36486670e4e1a7c34186650e4a1b7c033806f018e03045ac83991d12084c055816901e20044752c3811d2311640a04e8980ba070c00981c907063a4457540ab8302186c30c82251d120294055805307d93a265b483ff14be025420c4e278942068404281671c96257e4af8b0082cf2da41ff872916b100860b2816700423a2413a8e2716813a260378e270ff70ce45a040218042021430b86151d12024420883d507b63a941268275167a1fec59c4ea58c32185474480910c2e10441ea861b07b20d341fb80271d493a2601084a11c422cea71fc24f1b71008625086170c2a0c3471f80250042009c06580cd04463a22759cd891631389e0428615061a2c240478e4d04de392c1118af116d6070c0e6825d15b600f45b9805d01c20fec05b86670e4e19147138b609d6309d419c4ea9812210441ea83d901aa0d3407383f69aa72da41ff8d529d4b01bc2d080d51d2b03a42df4d5380de017459d8b6904ea038419e82bd05b62bac12b81c91aa602da746cd89162938fe250830d1c7e2c045ac8e4b811e185413782230066185c20883d89c7f0c340b2895f88121284042806f0c36185c30c86150e52024420883d507b20f6c019834d07ee257c0738d5901aa36fe1378b048e53017430a8b0316d2023c726826f01c21ca26d1c5270b49356604287fb81c20e643fd495f8c2a093412980d5044603a457b472984460e6457581cd04ba2b4c330c0b7007a04b63348e0b00e901be0d4812d01c22acc037812d01c22d72190cb8108c22a6a037c5dd035e174c0d58479035a04b4070806f1cde198458283210c2e2cf45b9830d08c225c2190c06f1cde04b40708b05035a2cf418681ab025a034430a86610bba06bc2e9847901c20364061806b0c2e2dcc5308b77094211841cf8b6912be0f541f483ba825b06a40968aaf025a06a40378e6f1b3a066c02e8729035606b40d78953064202dc33387270d062a445808b3901ee355e186817094b719bc05b4729825a06a40378e6f1b3a066c06880cf0192030c02e81ad035e2ce44a98321016e19ac38786b914b61ca26a8c30d0c2a35425b2ca9709422a4a394ce6f16020c3430b861516ce2d84250863316b20cc41ec82bd0e51296e0d4806f1cde367406780d1025a06b44a9819b00ba06bc19080b70cca1c9436f80c30c2e18542d085a716ca2d845ae83af0942106c75e8b5892a7254c12c8b3892a739bc58043299d26355a190cb6107fe2d72169c6150b42169c5b2895316b904b60d4806f1cde36740cd805d06420ca40968abb15463a9412d80b6825b04b4169832100de39bc30b85d30c2a17740d681af1cfa2bf45a38a5b151a11e42308b3b0a8612844f94d5795fa096c5a3412d85a60ca419081a900de39bc6ce819b00ba04b40db8d5915fa2d1c12d80b70cce1c9c36a8a5b1b7e2cea52dc1a900de39bc6ce8329033601741698321168e2bf412d80b701a2033c06480c30c2e18544aec3d91d1a0d3459b42d386520c840d4806f1cde36740cd80cf0192017474980b70cce19a433587270e3e1c3c341869f0d921bdc75281ab035e2144169895d02d23b0400780f501ee084c53482251b4638ac541822b149525760d781ab00de39bc0d480d10186017430b86151cfe0c3474a8b05150e2c24581839908c20f641a1838090a3367430b885112f605c407b8e4a90a339fc1868a87161218cc23084ce85a706040d4806f1cde3674194819b00ba0c8474980b71d4a06bc0d5866b0e1e1ae4334871f0d92199c393869f0d060b4c06481631d82257452d8d571c7e3aa4112821310a2071c5414ea981a202f4061861b0c2e186430a80a50156007c02983d907d9) (ReplayFast.packedGroup 6 0xe642d5841e893f127c0af4b539d720f5a50ac05d016e19a438f86c90cca1c9436f80910c2e18540af8ec10686169c1ec871b81820a321afc09d015600845a98a1506be037c0708b3d04ce2c5a1afc021015602745a98a150a2e024430b861501a60f641a68343049a3a3c0d0808500ba02dc33286690e4a1c7c32786c906be099c70c8eb50a321c6c573435f8042145c02e8b3915ca0d7c59b4a158122185c30a80d307b20d341a1824d0ba6176c2958e8f0342021402e830d142a02dc0708b5d16f218cc4c18b6d8a322bb250aca1516d92bce2878af296db19a438f86c91d1e01745b38b5710fe0e4c262838096a72db45a98d5381be038459e8d89162d2d4e04e802116da145c12d8e8f0342021402e80b70cd21c7c34b8b531c32354c74780850342145c12d805d016e199439286df0b563b0270ccb3915d235d45894b5380423a3c04281a1013a2db428b825b00ba02dc334871f0d2e1b2433287250dbe02ac70c8e8d010a068412d805d016e2d4c6ac4e8d907e344a70ccd5316b92d4e5a98d129ab336245724b538cda1bec388825b0a322d4a6a9c25b00de01745768b3d0392146419e82bd03fd344e6c48b3896db0084055809d10830684042830d142a21025a3c34d01d20fda50ac63310fd210642080e116f1210612c8e8f00ba02dc33286690e4a1c7c36f86c916ce3a3c43f8b79107f01741cc80910c2e185426286478702127e20c834307b60f5a04ec09d093e15267378d9915f9127e010809d0a2e02ac0488e8f0342021430b8615093e1524069824d04da098c1ec8b3915ca2c441a6851901be3b1459b4549893e008404e8517015621142a486c104aa097c6c48ae08a93185c30a8091044600cc1eb83db043e08942e985db0a563a3c0d0808500ba186405b86650e4a196c36f88431a260fa473c80a30b7621042a4883f083a2bb428c8b5c8a9318542bb857b1bc6058c41e451782de2d1a24fc09d00423a3c0d0808500ba2c3456f8afd04be127c42286470a2d127e0108b0d15be097c58080ab0122185c30a80d307aa0f6c24f45178d2e097c037833d057a386204ec0ab0122185c30a809d01a609341ea83db0a9239bc28b45498156024430b8615013a034c1ec8033049a15241318221142a037c0708b16942b00842e986150c2e02ac2ed852b01220f641a683d51d1e0684042805d016e1994392864f0efa18cc420c61b0c3218541fb85bb014621040b18987130615d44c448418c2a21023bec05d16ce2d5c38dc03f072601d22a4c0ab0122185c30a809d01a60f541ed824d0a2f2c0424fcd59160902760558021108a02747378b011cde3a4c048849f0942185c30a8b0506160304754430b9cde2c1458686330c320c2c28a85bb0efa2bda28ac6190b720a32185ce6f160a0e6474780850342017474980b70cda1bec38886650e4a1b7c58686330c3218541858b530a1a145428b85c70e361c543868b6d0b762bdc2d7854914292db603480910c2e1854102803307ae0f6c14685a708352d4e2d5858a908b037c06c80e1160a2c5c73c8a60813b008418c86c10ba6185430b80ab0bb614ac0488e8f0342021402e8619016e1994392865b16a618cc5b6821f0446089401983d707b602740b18987130615d44c485bb1cf2344c421c039013502761ed822500ba02dc33287250cb6174c2ed852b0c32185404e8d131cf2028c2dd8841908a210c2ba88409a2729845288a5d0732344628c832e96db18cc0108e8f010a068418c86c100ba02dc33686fb0e222c0456f85190b1616ac5824b538122021403786170c2a2c3410f8223044a00cc0e683d715ba0f6c689803d0136299a3bfc45902890cb62878b6c815700842508e8f034202145b480e101560cb4581877f167609c41338aeb1aea2c523bfc4a116d22dbc30c830d0c662d4c132877e96a712845b78633061a176c2e9852b1bfa260a196ce8f010a06845b480e100ba093405b86650e4a1a945b7826d04c62cec58a85af1aa502ae2508b6901c200845b78e8f0342021402e80ab16a62c0c12d80b70cd61c3c35c832c8eff16ec58a877d8b5e2622196c06f1d2a096c0d0830d0c661dfc3be832d01aa03bc1a08b1496a7017430a808f1c9a088c57581c304be37f433e40ab882a008630b861501560084048841107aa0f645b083db06860d345a9803f07262dcc042805d01c20ff4688824d04ea2d040cf812c9a230ff407086150b4216942d3850d083634440af4de781be100c263402181562dac042805d0c2a2dcc07083fb0042034c126826904e609d41378b1915e22d0458481c9033e3a323fdc6a51aa500860558b6b16e60fec0378de700422c24759819f0ff53ace30a85a50a1a02ac5b5881316823acc5b080a187f601741a380a0902718542d2850d07f60384042805d04b202dc33386690e4e1c7c341869f0d92353c5b0815f80ba02861cc8382804318542d085a701562dcc0708021010a01bc02e861d0c32023c726821f04462bc41128025039a03541418b19049609446ae80a102be204a6f3c0ab16d62dcc0378de70ff53ace5b583fb01c2021402e86c90e3e19a405b824f1d65379e0558b6107320d1c06080c707f60384010808500ba18540cf8adb1612096405b86650cce19a439287270e3e1b7c34f86c9070614342cf85a708360f6c1e183dd07be085c5a98a65044a)) (q (ReplayFast.packedGroup 6 0x8430a835f04ca085c5b784130b42169c4348b68842f01a418c8259010a067c02e80b70cd21c7c36486670e4e1a7c34186650e4a1b7c186802100de185c30a8d4f159e0e640508341070214341ed83c307be11647558779042e135411280c1082602a4533435f8042176c2e9861515de2dbc209835e95df0c6412c8085033e017405b86690e3e1b2433387270d3e1a0c33287250dbe0c340108d4f15ce2b3c1348b7895cf01bc02e861707320d041c083c308b2086426a81c908262bd2567c06f00ba185c30a877f09aa11641c4850d0b4a2de23bfc41316f10d061cc84188633067c010808506820c642d68e4b0efe2af65b3840116b91dfe20583fd16f116b658083fd16090c6630b806f081e135422c80910c2a0f641a68343004e00cc18c805d0b5a393472582230d82098c05b86650cd21c9438f864f0d921df455e877f15d12af602e838107120e4c28c8ae68b5b185c20780910c2a0f641a6834307aa0f6c5808aff157a0e4c36287250dbe106458243418b5a37742d68261033e0084042805d016e199433487250e3e1b7c36483411cde2c0c58086919cde0d1c55e8691160a2bdc2d78868957b01bc02e861709aa11641c0839916091a461328e6f01822c141cc8db7083d0d062d68261033e008475c80ab0d22067c0428ae904c2017405b834101961dfe04786690e3e1a5c33287250d4a0984037805d0c2a2c4c3bf8225044200bc0e181f9057a0b1c09f8a908eff098413e85af16b90d060478615043e089433287250d4a0984589834104f51a460478261010a067c02e80b70cd21c7c34b86c900de18540f08aeb1bfa07ec0fe81c300260af4163822307122a4c065877e83c3021402e80b70cd21c7c364806f0c2e0d1c0b081e101a6135422c838107322bb20f0c08f0cce1c9c32286650e4a1a44327808500ba185410f8223044a007401781c3039a2af401e801503c201d407a82a1073a0e4c5368aef1a9a2b9a0b0c347011e017405b86690e3e1b2403786170c2a14641c4845909aa034c11181c30cf902ae047808500ba02dc30a82631cd6132410f8223044a070c055816116b1293e07780d482c3199c39386450cca1c9432d808500ba2b3c52e803d02c102ae042805d016e199c39386450cca1c9432d8a4f007a1ae45758a51068e02aa35cc05d0d71293e33387270c8a1994392865b010a01745698a4f068e00e4055c0ab012d3ae61308085033e017405b86690e3e1b245818adf160214640508b048b5b00842d68b6f16fa2c340478e4d06321b040cf808500ba02dc33286690e4a1c7c32786c916ce37461a38dd11d3f0e645bc4dd1811e01bc02e86170c2a0e0403a8459007200f426a8a6715ba034c6e8487b8cd21c7c34b8b0d011e393457a83190d8201bc02e86151d3e098c0e2822303f2009401782bd058e04fc54d45ad833e021430a841310f639bc13985a116023acc2d385ad16161b141cf87250dbe107c582487b898e21f4759887a9d6b0b1c6bc4eb39b7e2d6473cc3fb16b936fe20183fd16d121f6129825d15c121ee209819f010a017430a80b70cd21c7c36486970b5a2c043bb826f1d41211630c861504de388a3bbc05d0c2a2ba4580808f04de088c0e181fa8b5b185c037841309aa116402e86150e520d1c1c483810a1a0e646df85a4898f104c1e0c5db0ba618541afc2691b45027607b82c71c0d00862ed85d3004202745c0835f16c20f042638331168216b40b28d9915e214ac28c887a8b5b2e042d6825b0816021402e81c90d73146433e4331898e02140cf830d0661131e0708b7286632e0412d8b6108160cc458c84c716e6145630c86150b5e16ec4c4857f1309131e2638b7e866321f45c08b610816096c02e80b70cd21c7c36486970eee01a4335870f0d72199c393869f04ca2dcc28a815f0a1a081410481c3057a08642bf83308a2b099404886170c2a0d0c1ec80c10a291dde5c0825b16c2102c037805d0bb6174c578852b039214640ff8777070e0af41638459028a2a5a1e0c021013a2e041af8b61081602440428b091c9a2bc412f8519108a0f045a0819f1cf1211604e8b0901be21141318b189cf321f41978b6090fb2d841cc8b7286bf008404e8b810bb6174c30a8b6b06be037c06c8b1914ca36245a084c91612150c1868b610a422dfc287897e90832bc45c085db0ba618545b0883f8a561fee28c897e8993098c73c435f804202745c08b6b080e0d7c5a083c11612150c26485ad9b322bc2264c09d07822c24042815b0c2a362458c88d51aea132443e43c180de09da1afc021013a2e041af8e6f1aa22c221afc021013a2e042038085033e017413080b70cce1c9c34f8af106be2c242a1830d039208621afc09d00422e042038085033e017413080b706be2c642d68261016e199439287fa86bf023c33387270c8a1994392865b013a021402e861504c639e410f822314ca08940e1803902c3210c04b83c10157058400a409d804202ac04e835f108220fc0708e199b322cf241fc09d004202ac1af88410a2e096c74781a1010a017405b86650cd219b4392871f0df61b7c36487111c3236645888b39167a162641f85af1d52162270cc0211d1e027405588411c32145a754c399093e15d420f449f8732024430b8615093d386604281a104b63864746cd8916793866689805d0b5702dc33287250dbe) (ReplayFast.packedGroup 6 0x1b9438f86bd0d9219bc1c380b702ca14524b5c27316d90f3e1cc83fd0a92185c010806f0156135422c8217010a01743bc851712c625ac0b280b713020f3a4b5c5d30bb614ac4b589888ef30e641fe805d16da093413a826f15fa2b940e485ab07020d0c1a38abd167516ae30a86c50d9a1c9437d86df0d36107c0fd85a70a1a16722a4c2170a923a322bec2db067915262a4806f01562dc410b85ab042e017405580210c2e01bc26a84590a9209941cc8b6d0a2e0ff40428615068e0e0436286c90e4a1c7c36f8669083e10641ef83c30afa02dc0b287790f6703bc41f457d9cde185412d857d14a61ecc074883e96db0ff430a85a10b4a169c5a8c50d1bad152610b85491d192616205861700de135422c805d130a0d0c1a38abd1bfa21a41c34abd8c2e1854504c09107b12616205861700de135422c805d16da0e222a4c21701560f0428b85490a3235622a4c05d0156008430b806f09aa116410b83c10a2e0e642a483cf0816174c2ed852b010a26144c4c40b1bc6375a1e7c40b0c2e185433286690e4a1c7c36f86c908320e041c383db06860f3c6fe45498732085c05583c10a2e102c2e985db0a56185c010806f09aa1164042805d068e0e0436286c90e4a1c7c36f8669083e10641e18549130b059405b825f1ab115262d38615130e15ec4b440ab842e00842ed85d30c321854209851701562ce45ae8549162616ec6cc88d38b5e14ac466c8cf11a615fc46b4549842e344c055c2170042104c28b85db0ba6186430a80ab167a15242dd8d9915da14ac28c88cd119e15dc4684549842e3a34055c2170042104c28b840f07f2021402e86190c2a0e64055825b0a9216ec4c48d9916762c442a185af130a059473a49898042104c30c85490b76085c28b80ab04b60e6420783f9010a056c02e85db0ba6185429589890a86260405b816512d2261c2bd8984931301bc02e8b151bfa28224c0c6690e3e1b2433287250dbe0e64050851915c225b62d7841e8a93085c010840f0a9216ae6c48b3a8a93152410b80210826145c05586190c2a150c4c38e5d12fe15ec2dc89848a930fe404282170042104c28b80ab04b601740b285aa8157085c2a480210826186405585bb0732085c28b840f07f2034c063815b0bb6174c30a852b0842087c11281e102ca25a44b5c5190a2a2b824b4cde3130107864b1808500ba078458a85af1ab9258e12a825f15c1108602e806b15ee2b7c28c8dd88157085c0558e6f12c502ae10b80210826145c20780d300de176c2e9852b01563a542108989042e362452c44218c36186404983df07e618544b5896d0afe25a2055c21707f202140b2816308420c6405589898992258e6c48afc8157085c01084130a2e103c1fc8a5301562942210c2170042104c28b840f07f22c0c57580ab84be02aa18cc03907be026432e87270dc20d0210bc21701c22d74010821701b20384530808b01be2c5c2da830d01ae01bc03586170bb6174c30a8421107e0f0418c8b790a560f5457683e909b614645a783b912c520fe034826501a91086010840f08410c661e08b6916f2150c18c45b594c213245824421842e038406c80df00421dfc5b48b1714c213246a88b048633176c2e98615107e2bb210bc02100de085c2078989063210845b88b5d0c3218542008ae716cd108604886170c2a008420783d9069a2d2c1ea83db157a0f045898b5d007e01741d280750ca61c7c37185b508410c664c4802100de085c20783190c32185420583fd16f219041398b711c45190604886170c2a103c1ec834d068600c40138640969f0e741c98b508c830964042806f00ba2bb45a781c9007e0e4c03a864f0e4a190434980151ac603dc15e813f1529262630b802100de085c20784d508b2024430a83d9069a0d0c1ea83db063209640cf808500ba02dc33286690e4a1c7c36f86c913122d2c5ae83a508312dc604886170c2a0f641a6802707aa186413280d501d234624c4c05d06820e041c98b4e842f085c6df8b59042e36fc73c42178632085c4c48d5116b1262610b831904b202140cf805d016e199439286df00420a245b38aef13122d62577c2731b760b4e13282d293130084144831904b202140cf805d016e199c393869f0cca1c9436f830d0c2a2ba40e4821907862d9c196859d0b4e34845ae432d80ba0cb204ec19f010a0272196c50d0cf90a262098b66842f0c6412c8085033e017405b86690e3e1b24010806f0c2e085c6a8828909aa1164434832d070d21a61cc8b6885130c6412c8085033e017405b86670e4e1a7c10b8d5110d201a42b986690e3e1b24186861901a62da41cc8e89042608941448b150b7616bc317898885130e64042819f00ba02dc33287250dbe03040698289114b169c20f4869842e0c6412c8085033e01746a88aeb06bf37f445242178042186430a835f10d2085c5b7841315cf09cc711421786320964042819f00ba02dc334871f0d92199c393869f0d06008403786171a9e085c069827309aa116474f838090d30d7c18c8259010a067c02e80b70cd21c7c34b86650e4a1a94010861510d22dbc5758b150826372c2868e270b3921a618c8259010a067c02e80b70cd21c7c36486670e4e1a7c34186650e4a1b7c186802100de185c6a78ae70efe135422c8381073a136c5b8435f86320964042819f00ba02dc33287250dbe)))) (q (q (ReplayFast.packedGroup 6 0x1d40a7815902a600dc01c803f150e2c1c5378a5315fe064c2268d1a940b0e642088a0506812bce208841301820d041328e6f00d20084042805d0ba6177457980b7051a165410482d508f2269430b8b4b04b22d0c5464b4b8c2e2a1c5a1c461116d2bce1a08399140b099430a87298cca02ac392850d0dbe1ca24d2cb4104b22c22055c6690e3e1b2433387270d0602840af80ab16750d066c48340930b36c405b464784ae358a1a0c341167a0d0432383f907821e9e5ae840b16f1191e32383410f4e067c042805d07821b0405b86690e3e1b245bc898516b91e9e01086170bb6174c209877f16ba2bb4295851912ea280418e89a48c8f0d04576819f010a017432383c10d8202dc010806f0c2e176c2e986150a5628145a185190f4e27f44ba8a01061a18cc2bb8b091ab227fa323c6470d822d2c01086170bb6174c2958b5f15e22bd43198af314012d7e0cf808500ba02dc334871f0d2e034c06380210c2e18545af851912ea280418683230c662c246e681fe96bf067c042805d016e2d0e0108617170221ec56dc30d0c6225ea323c19f0682021402e841116d22bb45ae834704ba02dc334871f0d920dfc1c1839f16ed0dfe2898b768683191c1a08ae506fe00840378617168613541e084590a2e2ce430b85db0ba618541cc83c90a3214ac3628a0115b627f25a1c021010a104c2078b390a2e2cec28c834701422e0c3638a998e4e1b521a0c3410c8f0fe41fe840107822d9a1a0c37f06820f0436086469353023c13180d48c8f185c03784d508b20f04042819f00ba02dc334871f0d920f2433387270daa199439286df0c9e18545748b67013a2a442348b5f075a10641ed864716b2214604883d48c8f0084042864707be3a6452e84c916010f2602e839915310d060cf837f0042021402e8413081e1b0405b86650cce1c9439386df0daa0f245748aeb15ea0d1c6908340879302140cf805d016e199c39386d50d3e1994392865b081e034c06380210c2a2d0c1cc828916b221441e483c70a86001c4d44b43810a067c02e80b70cce1c9c36a869f0cca1c9432785d30826176c295840f019a00845a18b5910a2191c1e34b43810a067c02e80b70cd21c7c36486670e4e1a0c010806f0c2e2d0c186817112ea03c400880f70a320e047488a9a968702140cf805d016e344443d437f86fe2ce45a1837f004201bc1e08a049b4303bc0e04a058c2e176c2e9861516c22d9c2958633140225ec50287ad0aea0c345038b011ab3098c6a74d5380ba02dc33287250c9e01d4002867c9a9f1854047821f1a9b0a0c06a4b4386fe2d0c59c4b839d320f1c57e83df099229625a1c37f004201745a18b4a899f18cc2674b4b8042185c5b08b670c66230a5a1c19f07f2034c06380850c2a10445ac8ae904ba02dc33286670e4a1c9c32d86830d3e1b5442883c7000e353c4d4cb010992087c52e82250135214612e80c1018e02141ed83dd07be2d2c52e84c900a62c044d480a88c8f0174003807486ff0084042805d0c2e176c2e9861507fa0e6432383c10d8214ac1bf8b4115ca145c0d08b4286ff191c1e086c107320ff4010808502b601bc02e86170c2a067c05b86670cd219ac393871f0e1e1a0c36486f715321164077837f01220f64013803101aa098c0a0885086ff19a438f86c90cce1c9c36a85d30bb614ac1fe8021010a0dfc0af8b831bfa14641e38d219d320f7c56f84c914a12e0e334871f0d920ff401085d30bb614ac1bf815f16ff2bd45a9c51317050dfe30b834706fe2dac5b7863314012a661c0838706860d1c55e8dfd16dd191e1cc83fd0042021402e86170bb6174c30a864716822b940d08a990a2e1b042958b438a3202dc50089fd0cca2b6e2bb8da095330ff4010808500ba104459d8347153202842898b4295331b1c36487270e3e1b5433483c7016e0f7c12b86cf94b2132457e464787320ff4042806f00ba067c36786c1082a02dc33287250dbe191c22c8a99019a031c30b8615028200c45a94a99810a067c02e80b70cd61c3c37b86670e4e1a0c06980c70042056c30a885106422b6c111846103861ae454246478cd21c7c36486650e4a1b7c063839907fa017430b86150c8d1b3e0cf80d3019a031c1fe808500de017430a86cf08b22a6405b825904ba2bc456f846104462a14017814095331044069839907fa185433286670cd21c94393871f0dbe1a0c36480ab02be22962868729914a167a367c411033e034c063839907fa021402e8615153202dc12c825d0e522b7c1a384c9043e0e0452882250d9e0f7c72b88429533017433386690e4e1c7c34186c901560e0210bc2170a262bc42308a84842f2dfc2308a988157067c010808500220d1c0b8830d0e51008610b8d53015600845ae40ab8156366469040ab8042085c05585171a423624469c6190b76176c2e9861511a62c4a690c021042e2ce2689c0b71b6604da055c21701560f040108b391313186430a83cf84ea388a010c217079e3864010454984e636ea010c3cf0a9202ac10b8021010a01744c48517081626144b186c90e3e19a405b81650ba6176c295861915da16ec28c896896db0d0c1a38abd16d126261e780ab042e145413a8b3c8a2b176c2e986151b450f3e2a48617004201bc05584d508b2085c042805d07fa0e641e78e6f12d6145c6cc8afd1622096c2d7841f0dc6) (q (ReplayFast.packedGroup 6 0x39ec1c0420d8822034c0ae808500ba186430a82e71d360832173c41103c239bc069815d010a017430c861515fa2bdc129820d816e02ac28685bf0b3d07861cc815d0042176c2e98619066216ec29582e703c2067c28b84210b5e083458844218c2e18545038a030afe27fa106c05d15c2198428c864a83c3057419882e70c3216ec0698021010a01bc02e8617016e0784334871f0d2e083419e816f057a386c57085af118108360ae833105ce0784106808500ba02dc2e985db0a5618642dd83990d7210845788ae515ea103c18689811bfa25a235cc20d02ba0b9c010842115ca0b4c57a4421810a017405b86670e4e1a0c33287250c9e00840ad8d5300ea146400185171cfe05c2173c6c112c605ba0f0c6190c3a057430a80d3018e056c1cc83310842087c11181cd04960894019808500ba02dc33286690e4a1c7c32786df0d920b9c35c841503c237445b746b98732185c30a83d707b60fa420d85af0ef910862e985db0a5618642dd842116190b9e57082e7163a071435c433181a601bc209833106721a02394c08500ba02dc334871f0d92199439286df0732185445280a08663034c037833906611bce2868e348d2301bc19c466180de034c19e82bd018e370c57044cf861a21e2198c41101a6031c1cc815d010a017430a84cf0662088c0e6834115ca2c4456482510cc10d061cc815d010a017430a887d0681133e20880d307320574042805d0c2a3a6c1a0c729016d0cc606080d302ba021402e861515ee2bf456f8253016e354c332850d0e4a167c32786a50b4e01d413e8039007608945298d9714dd0576037834102ba059c5ae816707f2100c5b88b6882cf0fe41fe83fb16e22d620aec15d02ce067c746416782ce05745ae42d38c2e0c34319897a82cf36240ae834104ca39bc010808500de01740b38691065202dc33386690e4e1c7c36a86c9167a0b4c41b833116e2133c43483470dae2b3a169c08500ba0d04737826502ba059c3488329016e008430b82d3061a25ec3198b788d23017430a85a5160a143459e8b6d16ee09641cf8dd482cf05741a08e6f010a01740b38363065202dc59e86670e4e1b540ae8363068239bc01080850d220cc4207877f0dae2da21b1c41316e5059e0ae83411cde00840b342d38cd61c3c37b80211d7e21ea0b3c617167a2b6c582415d868209940348021010a01bc30b816705a6067c6c480ef01aa022c04887751672296459d815d06310b4e6c481670682021402e836312a602dc33287250dbe0b4c3798b391cde008403786170c2a2d9c5b88b01061a25dc3d7c54316b11bce5778b6085a7021402e834106c6254c05b86650e4a1b7c16987af16710b4e0b382d306810d8e0b383411cde0084042806f00ba0e643798363065202dc33387270daa20dc57e85170dae2dc459d48378cd21c7c36486670e4e1b5434183411cde0084042806f00ba185c19884d508b22dc41c084cf0022355a198c021010a2e0458483310dae2daa1b1c39906820994737881306c62d02409c39900de017430b84d508b225aa1b1c02100d6185c30a8b0910260c341b18b6a8de7059c1a082651cde01a4010808500ba185c30a86f3065202dc33387270daa1ebc57e85170dae2cec048895c8f5f059c1a082651cde01a4010815b00de185c07780d50eea1ebc3198e7e8de7059c1a0826500d20084037861b0c2e186437980ef01aa022c0488a5907e62cec3c9c3df0f251bce1a0826502ce18542d2850d00d20084042806f00ba185c07780d501221dd43d780ab064a02da1b1c77512c20f541ec83630775059e6c481668daf0d1c74c4653870200441a3813d15250c2e0cf8b3882cf0c2c59c83411cde059c18580210c2e186430a8b6716020c344bb897b0aee16e44bc430b82ce0d047378021010a01bc02e86170c2a0e64185819f033a1a0457e8517151a103c59d83470a862e0c4bb86d702ba1c7c18c88370d92194c52c81930de629d4590803b02a601ca185c3411cde059c1948021010a017405b830b0cce1c9c36a89a51682145c2078b3b068e2e0a4d2c3411cde059c194808500ba02dc33387270d3e1a0c18580c104ca0084348830d02e2003c74546919cde2c2420784cf8cd21c7c36486650e4a1b7c737887b0d222c0a185c39902ce0d041328069010a017405b86650e4a193c18584cf0a1a08140e58ac9007a01d2267c399065d0c2e042805d016e199c3938683098610541cc80c1018e0d0413280690042185c30a830b061a25ec756896102da05c43198b57030203c407a834d14fe0f5c02b836902450c2e335870f0dee0efc1a08265004221ec267845d06151bce132806905aa3924104802f0a1a051c22c838682cf0d0473780210c2e104c34081670da72ce45808adb16c11a060cf81a11681059e20983411cde021402e8a05016e2694042805d140a02dc1cc841106820994034802100de18540b3825916760d1c379859f0b4e355439286c50d021b4c1c083cb08b211841088a8d02e203c40a046f3868e0e64010808500ba143405086c50d8e1c94393864f0d061b5403a83cb000608440b84167868239bc042805d140a02dc0108af307321044132861515fa059c57d8b430b3e169c042805d083e1b8c37286df0e3e1af439286530d161bcc03a84cd00060c940b84b43873239bc02e850d01421b14392864f00ee) (ReplayFast.packedGroup 6 0x8403785b50c8239bc5828aa302ce02343d98021154635845438617011a01bc0bf80fb14de052401d888d00ba104420985ad1612194c383c3c50da70e6423080730d730e04330c8090c9d133e010806f0c2e18545558afd011a133a320c3c10b6a09a401080c70822104c32086530b5a0b9c12e837e8b6b036407085b486ff02241fc82690042017405b86690e3e1b240b68ab306c60dfc6b08dc71529194e010806f0c2e185455784cf16011906010806f0c2e185455084cf15bd16b6010806f0c2e18545588b03099f37140bf416d911a0f0c0b642e78346069c54b8d61156d05b6044839900ba185405580b70a1a19942cf87250b4e3b1a055c05d0112369c05040218156037c0708b171b1200820aecae50a2e185c2ed85d30c2a14ac59c851913f9008605580e101b2037c0108617162e2cf426785b481570084055865305ce02ae33085ad01562cf45ae815d02da0fe410680ab080610245b4864116e51a4649f89288b5b16b4330c16d01561e9a2d6c16d02ba16b4185c3f9108905b6010816d0616194e0b78d990c2e176c2e98615118622fc2bf852b11790c2e0b682e784ea1a420b6c0ab167a0c2c0b680ab02ba008418682e6865b116426a42e78c2e25ec30a89770c3216ec1738b7886170cb473780ab160905b60558653010a0174185815d065a39bc54780b70cce1c9c34f86830cc22cf4055815d0042021430b830d0eea05c40b6800f01ea060410982250452089c53d8a6115ae083402a80c1014919867378b04865b0cb40558b5c879f382457a427b811e02dc33287250d4a18544c2867d057a070c49f8221044a09ea196c0ab065a057401085d30bb614ac30b86190c2a2bb42dd8b790a320f3c4ff4653833e2cf2196c32d0156008430b84cf16790cb618580ab0c2a2bb45828b3d04ba023c1378223043e067c0e182250ca50c2e055815d162d02ae0ae80ab07f20ff42008b67131210041fe83fb16ce008430b8b3916b2392c26785ac83c30c341638914815702ac0ae81e106163664469816e86170c2c055832d167239bc0ae861903c216ec05580210c2e2d9c58085af061a25e2196c30b02ba18640f085bb015600841964653810a017405b86690e3e1a5c0108d5f03f20af449f44218c2e16bc3198a06865b176c2e98b670a561ca2185c15d01562c4a0f0c0ab02ba02140ad806f03c209d419e82bd16260c2c737820d05a20b6c2098b271b562a4471f8b0086170574589898900de09d419e82bd010a01742098ae916c209440d08e1d016e385c58041e181560574010861703c239bc10684130da50786055830b01562ce40ae86190b7e0782108c7190e0d0786042805d0156078412980b70cce1c9c3418421004218542ce8211061a05c4007832d15d1084605581e1084218542d0826f04220ebc58544218042021402e8615018e034c209868115d22ce412e80b70cca19a4392871f0d4a1a5c210850d0b3e169c6ae827f044a24fc10f82bd1ac62c02210cae900ba372c3bb41e182ba2c4a055c15d0042185c2ed85d30c32185405585bb03c236640b7852b0e5210845708519079f37ac4fe41e182ba186405585bb03c20e64010806f00ba185c1e78e6f0ca619840cf86810a2e13542d7872908b22d42330c0ab079e39bc194802102ba18642dd865303c20e64042805d0c2e185405b86650cce1c9439386df0daa198428b8afd0b5e1b5c3d4841b1d7a2cea330c0ab079e39bc194808500ba02dc33387270d06199439286df0c9e00840ae86190b76194c1cc86b9061a198235cc96d16190f3e0ae8619015616ec0f08021010a01742ed85d30d8214ac1e780b7033e145c3948b10879f174c2ed852b0d8218642dd839900de185c33286690e4a1c7c32786c90d2e0f2422c84d5079e1ca419080670d711ca62d784208d731164037805d15ea0c8403a800503f20af40a243cf8ba6176c295861716222b8458e8b19068318cc28c8a00815707840ae86190c2a0f3c0ae81e1041a01bc30b80ab033e1a0426a84590ef1083630c861515cd02ae0f0839902ba0214037805d0c2a02ac74d80b70cca199c33487250e4e1c7c32786830d921a5c330830d15ca354c6b1807500ee143415e80070b4a0e0406584590266051454640ab82ba0834055887d04a22b92055c20d03c20e64042805d0c2a02dc1088e4b04de3a840554211810a017405b86690e3e1a5c33387270d06199439286a50c9e008430a8adf15fa354c03a850d000600142ce817103f2169c18d827e841b05745888af71c9609bc1a041e182ba008430b86190c2a0784737820d1b3216ec3298211033e1a0428b8afd081e16bc59d854314050846010815d03c239bc1068d990c3216ec32983290732021402e80b70cca199c33487250e4e1c7c32786df0d061b241088661061a25b428b46618042021402e8171000601d2329c6170c2a39c458e897712f60b9e2bb8978842318642dd86170c2a2bf457b8b0d0b5e281c50186330afe2c24050840f160508360f080d300de104c10686810afa36a2106c4110826078473780d307320574010806f00ba185c2e986150bba083419e82bd05a20b6c23c82e70ca6093c19889f3042225c2329c39902ba021402e80b70cd21c7c36486790ca60cc43308b311b722a5a330c7291d4d0cc658c846115110b9e5848b03150e0d1c6c684610cfe))) (q (q (ReplayFast.packedGroup 6 0x2234037805d0c2e177c2e980e10f4e02346b0817f02da0ba407880fb04c60a243248087016e19a438f86c90cf20f242da84611b3d1e9e0708d4900422aec5508ab10a3202aa0b6c61702d9194e0108e9c842f085c32980d3019a059c3c98617018e01bc0bf802f1b491e960438e068f2700845594653842e1dfc3298b5c8eff034c0638021111a01bc30b86150efe103c5598b6902fe150c01782231609194e2e981670bb614ac10b80210bba2de45598aed16e614646b08633152a11e424fc46113f10a262e985db0a562c24321849e842f0fe406680c702ce0084037805d0c2e038410b828905ce194c7378e9306c635840bf802f01e203ec5808a9114ee021c0a480b71c9219a415e8d648ca7008410b828905ce059c36087928513034c063888d0512103c3d786528f2703841fc80d3018e01bc02e86170c2a0d8c6b0817f005e03c407d822316022ba45488a77010e0b1c0a489b68efb0fe4446805d0b5a021c05b86690e3e19e42da854315d62a4c38c8a788b6b017454d8a7f0e322bd22d6c3f901a6031c02e806b0b5a2b7c5438089058e02dc6d98e1286c70084557421781a603340638167111a01bc30b861506c635840bf802f01f6088c74983cf040a143410b840f0eee10561cc80e107f2034c063805d015616b45498a79010e00ec0a48d5a842f059c1b183cf019a185c063806f02fe00bc06982050a1a105401082e701a61854063861700de0d8c0bf802f04463a4c07083f900ba085c0698615018e185c037836302fe00bc1118e9301c20fe401082e70bba35842e98479082a2c345848a870c6611843d28a14879f034c30a80c70c2e01bc0bf802f044603ec0788d61111a177c2e982e90b6a103c1e7877783462a6c54985858a862a1a1e7ce9301c20fe4446805d0b0a190c04380b70cd21c7c33c83cf00ba146454d8a7f0e330b1c70845858ba6176c29580e107f2034c063805d01562dbc57585ad152629e40e480870b0916d66b085df0ba60ba40698615018e185c037817f005e088c07d80f1006203841fc802105ce10541eb83db0b6a1922369cd9114cd192601082e70ba6176c2958e9300ba2e045848af1152e29f404385190392161616381490b0a25122dace930732038402e85b50c86021c3244643961a146456f45b58ba6176c2958e9301c2017424f8217810e085a24fcb0d15be2a1c31982c712890d8e07083f90042223402e8abb04c20d8c7378d9d1c52103c17380b70cca19a4392871f0dbe1b24754436380422aec130839901c20fe44468aa10a320d8c714840f06490d8e010805d0992190c526432580422aec55085190ba6176c295826101c20fe402e82e7082a2adc31987b1042f02dc33286690e4a1c7c36f86c9093d059e010806f0c2e09a41e2816715562cf4046817f0046293c0108e3b1556185c046806f02fe03ec53a81491c5e01741fc841108262cec5a08b39068e1b4a0b3c269004201bc30b82170eee085c0b3802106c60c941e043638c36185c30c808d0116024452683f30f262ac2192c06f0f65085e0b383c5004201bc30b85d30bba031c1fc841108260b9c38c821715660d8c5b48d6102fe022454a847901e211844fb8971064a16d238cc02108260b9c1fc80cd018e0f14134806f00ba185c3298aaf010e09646b0817f016e2a4407880fb0cd229dc38f81490cf204d438c82c715d1085e010841305ce10441fc80c702ce0f14134806f0c2e174c2ee82170b5a2ac45b5808704b235840bf8a9308f203c423089f712e216d61918e06842f085c737802108260b9c1fc80cd018e0f14134806f00ba185c2da8d6102fe00bc07880fb040a143405080ab0d9609643878b09150e29bc33d870788c23ada2dac089042e39bc1cc802108260b9c1fc83c504d201745518259016e1994392864f1caa01d210bc02108260b9c20883f9018e0f14134806f0c2e085c57585ad15622dac12e80870b69085e010841305ce0fe4063826900de185c30a87071ac205fc0178223042e09643bcc25d15bd085e1a3808907320f1402e80ab016e19a438f86c9042e0e02383c02108260b9c1fc83c515420974055837f8a262ae20b3c3c504d20084037861702ce2aac59e808d02fe008c52780211c762aac30b808d00de05fc07d8a75029238bc446805d07f210442098b3b16821c1c59c4167878a09a4010806f0c2e0dfc0b38777956605b6046817f0046293a0b3c3c506fe0084037816702da2abc04687b282db0f141bf83c082cf185413483c506fe16842d3816704b2021c010805d0c2e0ff41cc83c110260b9c05b816d0cca1c9436f8ec108362adc5b583db011a0f521e2c02100de03640708a611b222aca1bfc02108260b9c20883f9019a031c0b38259010e09a4037805d0c2e02dc334871f0cf20dfc38c83c515660d8c6b0817f152a03c407d877588c23adc53d4719804201bc02e8617155e35840bf8a91005e03c407d8a77029204d415e8e48878b0084037805d0c2e05b45588b6b1ac205fc54980f101f6118475b8a7886ff059c04382590042104c17383f900ba02dc33387270c8a10440638269078a1904576837f16d10f160438021111a01bc02e8617155e2ba45ac817f03920f1407880fb002a00ec53b46418042104c173841107f2031c037861702da2ac45b58aeb0b6b35840bf8a9301e20b1c6de416784d2) (ReplayFast.packedGroup 6 0x194c30b808d00de05fc07d8d611d26352402e828906322c0c5498a79010e00ec0a480b70cca1c94327886900e50c6630b806f1ac2174c2ee87931d26017404480b70cca1c94327888d1ac2185c046806f02fe03ec0bd81810efe16b418c85430da50a263298617011a01bc0bf80fb01e235846a4888d00ba0a2404480b70cd21c7c33c832706be150c1908eb714fd0d7e02e8a6f0e0e2c22193c58515350a2602e8b03152629e45b5808702921184689416d962a2bdc2a18b1c82c302ac0b380210d8205846b0816d05ce1ecc1e7877e82db059c05586c102c2185c046806f02fe03ec078802f0ba635843d785dd02da1e4c05586c102ce05840468d610f5e185c037817f005e03c407d816d1a9201741e480b70cd21c7c33c86990156059c36081611ac20f2430b808d00de05fc07885df0ba60ba43d78d4905120c9c718822506bd0f262ee85d308f2176c295808916de2a4c5b58dfd08c21e7a1afc5d30bb614ac02e87a71abe357428c8de306362612193cb1512b22a2419880891c0d0a260b0808d1ac21ebc30b806f02fe00bc07880fb02da352402e84150512127c043835e82db185406982230ef905862e985db0a56352401086191576194c5528ab1154214640b085bb156625a42d78327141d058628c808900422a9406f8161156e18cc46840ab82ce02ac106816d01560d8c6b087b302ce02ac0b68363011a358403787af0c2e05fc07d851504de03c443e805d10f6135422c884515be2a145368aeb010e052409b86750cf61c94387864f0cd60f2405b48479092211c18e885487930fec1e4487b82ce02ac0b68363011a358403787af0c2e05fc07d851504de21f402e884515be38b45428a6d15e2021c0a48e251b1d21160b3816d06c602346b0806f0f5e185c0bf80fb10fa204e548881314ed145630c86151c4505b60558167041a02ac0b68d610f66059c3d78617011a01bc0bf80fb10fa14541378415106f2bac5498a7910270b1c0a48d788f67008403786170ba6177417387938f2613523d7c06f1b223b2220ac3470806022443e8617011a01bc0bf80fb01e2358402e80b70cca199c33487250e4e1c7c32786450cf21a5c10b84150d332a145368e051d6d105630b808d00de05fc07d80f11ac201740e48015007629a41638d62842f185c046806f02fe03ec6b08a6f150e085c56f416d8156059c0108ab1041a0d1c201816700422a9412980df154214541378aa3039205b420a84db1569105630b806f09aa1164010805d073a0e042d58ab282db0084550808904a60b9c55b895f157102ae0b3802100de017430b8615018e033406983f908260f1417380ab1ac205fc01780f101f6088c320816d16b22a4453b8089029202dc33286690e4a1c7c32786791bfe04d47438ae882db059c0698615018e185c03780ab02fe00bc111864101f63584010841305ce03340b682050a1a1052320ce9b151e2bda20ac41516ee2c145b48b17010e379a2d6c3c500ba29bc5438b0500763aea0b6c0d30c2a031c30b806f02ce02ac0bf802f044603ec0788d610042104c17383c507f2017443e85ad010e02dc33287250c9e05b41e4c3c515da2a5453d8217829237fa0b6c16710fa008420982e7078a034c30a80c70c2e01bc055817f005e088c6b080f101f616b404385df0ba60ba432086908157008420982e7078a0fe4069805d0c2a2a945588ab3155e094c04480ab073202dc28686650b3e1c942d38d5482cf0084446806f00ba185c30a816702da2aac71d8517011a05fc717803101f629d40a48217010e096c2a18b3b07b22ce41fc840f078a2cf45a08399034a356a10bc16d099e098c57e416d82ce01bc30d86170c32185410b83c91cde09940b6865301220f541ec8b47107d0f2610b802100de185c30a83c90d3202441ec8aaf006205fa34cc3c902ce1b0410b888d00de017430b85df0ba60d8c0468d6102fe05b417480f101f6098c3d784d508b21ec43d9854315d62a4c53c81c9058e052409c867b0e1e1a646fd81fe8f6735845818a8703461ea23d8c05d15362c3457a81a3058e16d433d870f0d32358a3d7c2630c2e0234037817f01f603c46b08021111a0174173849f0f522c045b08aeb152629e40e48633058e052448f8135041e19ec46d870f05021a644a4857503fd1ea630b808d00de05fc07d80f11ac2223402e8089080e150c56f8a6f150e052416381350cf61c3c33580b701b219266c88a52893f00841738617011a01bc0bf80fb01e2358402e8b0d170216d40438e8f0cf61c3c3358649016d0f260b386c1042e0084037805d0c2e18541e484d508b2127c04883d9006600c41a18d4515762a846fa840b07121b3437d869b1212008402e8dcb1545127e10b861700de0f2426a845902ce1b042e985dd093e35843c9c4db08e9127e6a4802100ba2aec5508ab10ca614641a38e6b07122a7c36681c50df61a6c0fd43c98ba6059c2ed852b0d82085c010806f00ba185c30a82e7079202441ec803106860d346a28aad15762adc6fa8393081618cc1c187b10d921c7c33483c5016d0f262e981670bb614ac3608217111a01bc2ef85dd1a920f243c98d6102da0ba423c82630512021c3d385431bfa2dac5498633093d1e9e30b808d00de05fc0788d6100420b9c54d832115ea0b1c703864981b21b4a1e4c1671a92008417386c1042e)) (q (ReplayFast.packedGroup 6 0x3782037c3f9015601bc6ce84a101661c9c34a86f502c2059c22c84ca841b377c6a3416780ce38340a041618942373c1fc80670042289451a81c9099611640a282bd03fe144c52140b389420fe403386d502ce058459e8b39068e0f1c1ef80b314b1059e25080210c2e2b6c51741618942185c56d40ab9b3a02ac0108a2716062c342038adf00c2019c0378167016e0584582416f96122c342ed85d3160214ac321865682cf00845138b0d080e2b7c03080ed00ce19a438f86c916020d1c321838307120e2c22c807b00360502040c04d010102ae03383c116062c141fd8adf00c20084513806f1b3a104c05580b702c3037452980b3808e3602055cb0316020d1c5518b0909420fec0108a271b3a199c39386d5078e0f741ef8aff14a601346c0406f80de096412b8ae480df1de457e4021804236640554021815601bc30b861502ce0244010817f00620f640698d72804302ac010806f016609dc55140b380422a845578161016602bc05880ab00ba08dc0b78df51b96192c1cc8ab282cf02ac03786170c2a0834046817f005e370430b820d011a01bc0bf801b005e059c055888d046e05bc0b68d911ada213c70081ed0542085c2a1822914bd085e30b808d00de05fc078817b030202ac6bd8d6102c202bc5378217150e00ec0a48672846f3884055420d815601bc13b80ab00de3ac4329416181560f146cc820d012201bc30b861502c205fc01883d901a608da0b0c20d02ce02ac010805d0bb6174c5508aaf154a09440b0816f0a56102c28c89470eba3872106c0ab041a01bc1388338841b02ac106827d1b0e1eba13ec0df01560084728420d81560834107c24d1ae50836055806f0c2e1854106808d02fe00bc6e0827d02ce02ac446805d00d60a240b7816d0816101c2c085790b062c0443f820f1a610a2613e83f90156059c4c4427d815608dc136827d010e0224581427d911a059c055820d046e09b413a816d02de017405b86650e4a193c10b85431aea2baa11bcd73015508360b38021154a2ac4550820d07f62aca106c02115620224055806f00ba02dc70e86690ca62a8c38f82750d2e37dc19e41679b1202ae010806f00ba185c30a816701562aac5888e3b011a35840bf87af005e00c407880fb041a2cec1ec83d71672034c1fc8411081e0f6c26782230652145c5a08087034a0cc405b420d804202ac71d8aab0c2e0234037817f01f629d40a480f1004600bc0b387af111a02241068ae51cde2bf432085430a2e09cc13e8237034a15245a0423780ba08dc05b427d88062ce211bc05d0cd21c7c33c8e87026908360448021015638ec5558617011a01bc0bf80fb14ea05240bd818102ce1ebc7178dff0ca21c9c32e8b3d1b2229641ef80988157059c010806f00ba185c30a80ab012208dc0348e6f0c82083413e80af01660b9c20784d5157a0f543d9845906860d341ed8d6108d22a945578abb169e0e0455986c508ee0c9213ec6150c2e0244010806f00ba09f45b38b13155e2c0406f817f010e00c41ec83d707f20f6c05b8b5d0cca16bc39286df083909f630a8617012201bc02e85d30bba0a2413e817b02fe1ebc01880f101f60f641eb83f9081e0f6c23c831906420cc405b808701061922198c05d0cca19a4392871f0dbe19e41928a950eea2dca192c3990b5e106a190c05d161a2a6c53f8b79010e00ec0a48e46863306044468b1915120cc45388af7163a2c5c319862d007605240438399041e39a447780a314a909f6010806f00ba185c5528a811b3a2aec06f840b016e1994334866d0e4a1c7c37d86df0d921c4413e8abd06860d3455683930702116423084d5156d0a26010806f00ba35845528d9d1576037c20580b70cca19a433687250e3e1bec36f86c90e2209f455e803106860d3455683931d4909f60108abb08162a9406f8619081e2acc2dd8ab70b121082106c411041908de30b80ab004201bc02e8237015e02cc173840f09aa2af43d9845906860d346b08469155a2abc5a7803f0d7201d211bc16710fa185c0558091004201bc11b8b13155e2ba406f8d6102fe03ec409423782ce02ac43e81610c2a185c048806f0bbe174c2ee82371ac205fc174803107b20f3c2078a9515da2de45b98479058e18cc230893c846f21f40b0802100ba2aec5528aa11bea102c06f8237157a0d3455683931aa6192c00581fa846f0084207832515650586010806f00ba10447258abd00620d346a28aad154a2abc5508aa3007e0e4c06f80750c9e1c94349837f1b9502ae44680ab046e39bc3298d610eee05845ac80ab046e39bc3298617011a01bc0bf80fb02ce1ebc6b08e9302c20174044827d063202da13ec88d1cde0c9c13e8543160109f633287250c9e017453f803b04f908de0b083631ac208dc0d18a90846f059c05581610d820d8c30b808d00de05fc07d87af1ac220dc05586c102ce05841b18d610bbe174c1748289046e0c662038b7c846f38c40448617011a01bc0bf80fb01e21ebc6b0805d016e199433487250e3e193c33c85b5063208dc7168a8514da09f60a48070846f022402e80b70cd21c7c34b86650e4a1a9432d8225111a09f46af8575127e19f40fe83c3000a0714163809b150608dc525431980ba2a24538871915c10a2630b808d00de05fc07d80f11ac21ea43d841618156059c44681611cde194c6b087af0eee) (ReplayFast.packedGroup 6 0x1854727816f00f108de203887d033e185c2ef85d3094218cc34887ad05d206ac1068085004208dc07381c10302064c50e84cd01ea1bf40b586bd0d1508de30b87ab1c1e08da169c0b305a50c2e43e819f010a00842ef85d3148a2bd45c0806500c23a3c25086911c9e0af41748add035634940e2818103f21a6c37d86890df205ac26580f11d210b9e5698b150c3a18645818243061a238a059c08f0042185451480eb1c9e02cc0b7c01d008e396411040b38042347451440ab80de010c0b780ab01650b4e01080ab145105b630a816d1ce224ba13dc08f0c3a186430a87cf043d08de26680b71c8a1bda0e6caf71aa22c72037c1cd0c2a01bc13780d1134d073630c861d00861854037808f04de087c11181cd0496039c012801d10fa067c042830b01aa104c6e782371b0209bc30a808f043e08940108a251a1e366c13d86f31ab908de0108d81145101be30a806f01a226b2037c04310fa067c042802100de28dc5758b0300c2072418680c3046d0a2619f890a846f2c0c58a8a5f0452036c109869f0e4e199c05b8b6907fa2d620b4c66b016d01be021806f02d22b7c18680c315c22b7c576861d0c36186412383f314a20f7c11488dc82d3010c03780ab018605a210bc3fb1c0505a6209861709aa116426d806110fa187430d86190c2a091c1f98217061a05a458b8a610452238446f83c311b905a6030819f010a0fec11b8a5514c6038c05b86690e3e05a452e423787f60c34075806100ca067c04280dd07be02dc46e8665045208ac3928ac30dbe012c20c838b00f5085e209861709aa116443e819f010a2bdc5298b05160e036c1fd80b70cd22c0438f8169868e0e5474140ab818602aa0b3c0f502d1030e02380651b0102ae30e861b0c2e186412383f301860c340558167162e2dcc11484a111bd02ae30e8619048e185c52a8a65094202ac46f41678c2e0f7c46e89670452128458c40c38c3a1864123861715ee294c5848b0509420f7c47680ab9c9e3802037c87d033e02140108a251476289c514806101c60fec18681c9016e199c39386830d3e084c1128229044e286c511808b00a238ac0738a1d014a03d40c081688087185403780c3019e066c0558aab15622a84044806104ba059c74e8abb1cd6132410f8407153e29341128043042e026c06e8ab2842f0f7c5594167954209740308ab10112066c06880cf018618542d28ab30a1a0fec0b384c9044629340e1821682cf2ac455983fb019e034430a85a50a1a2a840108a21033608dc06e8167149908de12e8061128d085e06e867c83c3012c69a4167808e34d20aec6170c2a246c48a83c3121d02ae042806f01a2373c1e08d4901562cec5728517167234541a3851903562a3407b815d0a862bf43678e6b1592010c00a86450e4e1b1c6e38e7c82bb03441e0815d094206bc5a040ab8ba601bc06883c10bb614ac2ef816715d62dbc6fe81ab0155059e03781af00de03441e080bd019e0324061861502ce0a240b78217044502ae1748a93058e24644a2831d125901be055802100de2882055c0ab004228bc037c06f011e18541318237044502ae042819f015635246e7806f0c2a023c1318223043e08942648e6b03c208de07682368513174c2ed852b0042185c5128a45146a343c1a08a3e815701bc30a808f04c6088c0108289018202ac11b8a20815701bc14480c10c2a023c1318223004202ac11b8a2e851318540478263044600946a785a081570214055861500de023c131821f044a13247358dcf1d6607841e080c10c2a023c13182370445078601081e1146d08de0128217803a01e20f0c021144a28ec5118a1b04ba010c1ef80dd013737a404d406f8bb6174c30a806f01563a740cf8b3b15ca2bf428b85430a562ce40ae851902ca25fa055c0ab1556131c17340ab898e1a02037c1e101563a742e980210bb61854295806f145e2cec5728b390a2e019407685190a86085c0ae406f8ba602ac2ed852b03c23a742ef806f05d20c3411b8aeb15262dbc6fe82c7123108de0f080ab1d3a177c2e9806f05d208da13bc821063e209a11bc30d046e174c2ed852b0c2a09dc57a827d8a8624ba13bc615058e2a4454d83270ff508de2e985db0a56185448d89190a862bd45a98b6683c302ac2ef85d300de0ba457e8adf150e0b1c58685db0ba62c0429586430c5e2512055c5df0ba601bc17480ab15562a8454082c70ba617742638aaf08f22adc2308631127902ae03780ab0bbe174c17486170bba131c23c81e1046e2cec59c8b41151a118425088b6846f17742e984c708f20c343488b65046e2bac5ac8b6b058e118448942378bba174c23c861b0c3218545b284a115e22d84163891b12260f0c22d890f16f60fcc1f68047076907862ef85d305d2008430b8a25143e28bc68781e08157177c2e982e915fa2c0c56f8a87058e2a1c30b85d30bba131c580847916121184250893a80df02ac0378e9d0166019c106c20d1a49085e4bf8163107a377c03c4167861a18540b38543130e18cc42041678ba6176c2958b671702128430b830d05a62dfc4ba40b38042176c2e98615144a28bc51b8a45061a150c29587fb146901be1e080ef0042174c2ee841300de02cc510406f882603bc01085d30bba059c03780b3147d059e07780210ba6177451b80b382ce02cc23741619c1a04fa059cd25091a))))) (q (q (q (ReplayFast.packedGroup 6 0x52195c30d033e0964195445580c2191a229c0691c910f4604883d0815b022c05640a9811602a2228c5eb0a090ae62f782b8840701a410143d381220f4a227c6150aad082e034820a840f01a4103420580d20812104c0690411088e04782228437023c10d421d811e087210fc08f043d10860478d048443023c11044198bda114220ac6170951101e30a855887eb185c25543ed8c2e12b21ecc617094d04fe033813e828b019c0a2414780ce051a03fc06500fd029e04580a6814b022c052414380ce050a0a0c06702810f5e2f5850287ab17ac28543cf8bd6141a1e4c5eb0a110f1e2f68456878b17b422943c18bda113a1dac5ed08a90dfe30a855a86c718542aa407d80ca01f215bc5ef056d0aee2f782ba856b17bc15a435f8bd218420bcc08d02f105de046817682fb02340be4343877e01e2037c08f00dd0d062fd8d3c866301341da432980d233f2193c02114890c960108a3e8643008451e4319804228ea185c021146d0ba60108a3485cf00845164289804228a213ec021144d085e0108a1a84270084517420d8042290a0bfc5610c5505ee06f8dfe82df15742df416d8ad618aa0b0c0671c81057624885fd0c1902de03381ab02c1026e37d86ba80f33624021404b8d7a1b6a021c04b008602340108617035205fc011801b1a8e28dc5178089035205ec0c481811b2235840108a29143e383c50d8a1d04a6017c0d1804100f2025c32e87270cce085c51d4079804208941148e31144d012e02580690086023430b81a902fe00bc72f8e4880df1854484404b8c2e010c04681a902fe006c01180ef1ac2177c2e982e90042012c03c8a2e8097185c04681a902fe006c0118d91111a358407780790d22008430d8619144a28dc50f82c707860fcc0ae89228087010c0258ab1155e018c201806f154a00845108aab00d2177c2e9809b1552083419f8a8105ca0b04432409b804228840758e6f154609646ce80691c9e01e454f801b006e011c0268227046e29345568a8101b60f840d1809a80df012c021802100de2882025c04b008605b45888021145e03ac7378afd167601a430e861b0c32393c03c8ac9048601240238ddf009a089c53a8a59016e2cda0b6c021145e01be0758e6f00d2187430c806e809705bc186804b008639bc03485df0ba6084c185820d05ca0b9c0b6831904fa0a245494319966a2a6c19f82c112150b9e13985df0ba60b943488dbb16ca0b9c58a828996523a5c14442e785ce218a185c0eb0c3a172c2ef85d31c9e01fc03c804905720c1c24c860c846f01a40d582d5027d084e0b7830d0096010c7378617042621e401085491a1d084e0108a29146e186452285bb046d05be025804300d239bc0108a2701d62c0c57b861d0c3618647278079048601240238ddf009a29bc5298e0115fe02de1fa818307c22072025c0431cde01a430e861901de012c05b821300df05bc03780ef1cb5084e0108a371aa2291205bc0ef008639bc0348021144e359c02180211cde289c0b780ef04ca187430c8ec2809703bc02180690042012c1098a368097010c0778069009602dc109cd6704250b9e2508b6505822cc2109c0ef04ca39bc30e86191c9e3b0a0e6c1ab01a905be0348d6e816f0c3405b8021146a05bc1a38021146a28ec521839700c60c3412c80ef04ca39bc6ce86170c2a0a1472982251446071c73286a10e3e1b241c1850d0b4a104c687887882df008451d80ef0c36185c30c8a1b07e60f7c3b789671a1e06bc209883e8097010c73780210c3618645138b0502de012402580471bbe352c0268a6f15820fcc5298aff07be060c58584f9106105be0108e6f144e03bc6c94167839607c205bc4031cf102ce36c821880df359c124404380de010c5558aa50042288430e86191c9e05bc54f8aa30486089c42340ab811e341a037c0430c3202140378b3b15ca2c4405585171c662cf42dd80e30b5e02cc28b8ae50bb6174c2958b390e5214640b28968816700845178e4f159209440308d5d044e05bc57e40ab95ca2c440108a2f00ca02ac0d78b3d09b62cfc0598d6f159102ce30b841309aa116407183fb04a201840e28b39068e0e542d5838081572d042508021145e393c0b78b111592187430b861915fa090c113884c80f70194025807c80df02140218021033e21f403780ab035e01ec51b8aeb162a2dbc5b480610802038c2d780b70cca1c9436f80eb00ca07046ef821280f7010c03780ab035e059c0e680b3080e18642dd887d033e021401082e7061628946f98aed00ca03ac2d781c11bbe01ec1c5841f0dca1af433782170ef60c743da430b810a067c021887d00de02ac0d78167039a02cc6d68061080e366c05b86690e3e1b240108a3b00c2101c51a83470a320e0c26d839514790b9e0b782e682bb057418e8934839b010c03780ab0616073213ec615061a09f2185c6190b7606bc0b38dad046d059e43e819f010a2c7457a8b7900c20fec07180b70cce1c9c341869f02ce00840b78a448427387c03d416780422914075819f010a2c3473f81c9042608941148a671bca38ac0c0816714fd0b9e0108a251b3628ec03082d3816e16bc33287250d4a09fa11bc0210c2a289c51d830d0a8626d2055c06f008600840558a3716de2dac319816f004228dc72782e6815701bc021802106160b4c0558237147e05be0758065011e) (q (ReplayFast.packedGroup 6 0xd0e032820d00ca29043ae8be286170d0c185475d889a1d7431547ed858a00843d887b30f9f01945fc47b597e20f845c947b3871601940138017072e0e445ee831908ad1ec601082c507160194013801705d22f9c3d883a308ae2f623d8c02100ca2fb2010c02107260e9426d8cf080430b1426d80208f5f0ebc673477d804e005c1bb856b06e50086010838b004e005c3be839908ae33aa3bec027002e339422bc44d08ad1c86013801708ad18262f5856b0e6d115e1bb83730ad61ea21d8c3b1075a0ebc67a43b199de0ec467942c5858a3174032834b973e0ebc63042c5858a0d261cc82c9873e31a2162c0650efa2e82008c51904be376c6e9838900220d2c1a48e0705920b1430484570e411eb61c88bdc8f57139c22847a98046005c09381230bde1cda3a3c25d1d6914a63a286350e8d149629485d50a491e9e25e84288f3f009c00b85670aca0dd23c9c5670aba0f4a3bfc065178e0e5c5e5477d80ca2e941cb8b9e8cc3004c00286608ef7019c0328bad072e2ea23bcc56507ad1dde27184fa8eeb052c5d4476f80ca1da467b83af17d51da61cc839717f91d8e2b6862a8ebb008c00b81230626049a3a8c6390f011d360ff8d7d02791d263b487370ea11cf61cf8c9a8e6f0c4c6844731896a18aa397c6ed1c6d1cae3a0873706fa1cfa394c0690e4f139c29346758c4619d22bcc57903f5039612f81fa808f011c07247258b3213bc290457d84e215f238fc0c1017e169238ec34d07a11c660ea820284ff0cfc13f4717894205c238ac19d01ee04f2389c0e703160292388c25703fd1c3e22683bc8e1b068c09e40e581ca01f2385c2f510bd151e208854d06a60f4a281c5030a8d1c262ff8d3c89cb139427d470789ce0f5a08dc29b02360ae2380c3150ade028c123437f8116023c2b681e70491031e06380c50122023c2ea85fb06fd1bd608786f48dff1bfc61583dd184d1bfe1ef83e119191bf612b85148df717ec30746e1891e1b8223bc4770df3141c21e45a389820fca1bfc40706fe15742d146ad89921ab2152c29105491bde25b84870851122e24585fd1a7917e62fc86f70e62044c39e46f7821e04343b145f98e5e1d24088874c859717e416546f5884611f421f46f3854a1bb628586ee8ceb19d412446e9899213ea372c03900e6399c2aa46e18bfa0d7a36ec26b03a6081236dc3a909f2226a36cc2650da9076e45688a306b2225a0ecc1d903b6179a36bc087049e38f236ac1cb04091b4e28c83868da303dc35046cf81de2b2a364c4b907ce18aa362c0ef035e0352361c4e509f91b0602c862e8d7f0f7c1ee8c108d7b1ae418246bb9832054460046b98bfa123c69e46b781ce305a35ac055024d1ac62b0844e8d4b03cc07b8c028d43017c689469f80b200d210ac24f038e089c10a469b8816143c1c1448d8b5e09fa147c487091a0dca143c28f017e0a1a095c43108290496095801b02491a662ae862a8b870a9c2e184fc86f715942df437186e2007c1bd469780a60fa41a68372896334f42ea8450885712c421584188d27079c15c434f8bc211441eb8059069e0dca214c42908311a4637486b68d1f13a41b143cd89660f341ec468d89da00d2345c4910dc11a261408d4c8d0706fc0de80d48d03047c15c451b80c21b346e98d6b1bb6002c0fd41ed803607b2108c2110a3519f602980a68cf72144504834d1a3119e633d819d0cf119ee33d8c6b034a327233dc1a3033e069c63646798342067c64346618706198403a440580be11842028d2b027919d62f785eb03e519ce01f80df075201d2338c4ef06c5058607f8160836306c407f8176831316a4287858681f703ec0d4818902ed184e2af86128cdf03bc6e444f589ea179a336c5b7051519ae25f862a8cd308fc31546679cf60e02332c08704b21fb215ac313056902ce0438259061a02ca32ec35106e5195e0cb862a8ca735a40fc46518c9e0ffc28a464b895a107a324c01b1a39191e27483d68c8b09a414241cd80ce0732321c0cf0381190627184fc886f06ec21b46318b46168427784068c5f0d441bb462d83f6004c1c1443784ea10da309c4e9080d184625e84188c1b00cc1ba45dd8a2a296c3278e7b00ea001c1c045cb8bd218aa2e3c1371b2a19c22dac461027916b623481448b570af419942459c1601d2120c2450c4e09022c4ce150dc5161613a833a86a30d441a785e685fb181c17e458380c219f22c0c061130915e6031864a8ab7021c732455981121b5a04ec25d013910162028dc68aaf020c734415f87fa057a2aac08310850eae1d683aa8a9317a4309407580ba01d2038c05d00e101ce02e807280ef017403b41f980c207e204fc083013d0856043821482d702140b54171810a05c21c2c06307090e0e0318382812f020c04b438180c60e021c4c06307110e1e031838683ff01840ff41fb80c207ea0fec06103f904f602f813c826f017c09b413980be04e209dc05f027504d602f81348133020c04c4219810e08621e5c089079505762f4815c8a2f1c7c38445158e4a34ba285c6bf0d61142635f868e8a0f1bfc37645058dfe1a32281c7150e19133e38a86dc899b1c5436844c98e2a1c0222bc72b08ad131e35e8712895b1af437244ab8df61c42254c6fb0e15129e38786f6893f1c3c35a40158e4e0052248c7270d8511de38e85c688af1c5c2e340158c8a) (ReplayFast.packedGroup 6 0x3740208083072e0ff41cc838b064a11ec079810b019a01a4032805b004e1bdc24a8bbb09b61da40d284610f4600445ff809907a20f4c24e855109962f04253825702d102661f38098832301040c84099804e033455e83db019202ec03284db0d9207040c0818d0e6e0264181865f057a26cc38a813d034a2ec20c8c38b064a0e6401380cd0126064455e801706e60f6c06e8083072e0ff406580c9017601a4032805b004a2eec26d86c90ed206940e08181062a026410d865b0dfa2f020c8c38b0efa009c00b8d2306e505ee73086a30dad04de1c98cec8263115c04f411780ca045c3bf8bc8822f1ecc04f40db834a118409b409f81b60ec404f40db8042027c06d80cb019201a408b81490e5a04c426d817b075e32a465b8cf104a2037c0d285ab1af105ee0a4806900b632ac6798cb919ee0944070817b034a1942098c11700d204c46558cf31972335412880e10f5104c603483af195232dc669825101be1ea208bc06719260ebc64a40db8262036c08b4131871604c40bcc2c9074a0ea46794131819602ec01380170f3e0a2c2b7856d06e9045e1d884dd00ca0ba406580c90176070431583151a7d045606480bb0382137432b40db87160c945a483a916c5027e0328021178e04c404f40a5810e072400a409f8eb6019404f8be900ce2ea426d8beb034a065c05284bb0716121c383806514660ba431d8720814b03242a5409f80ca019c5d4838b004e005c0a68117087210ec5ec837301b612e43be806514660ba431580650192008c147809f02ee2eba04fc06500ce2ea407981370cee35c46fc8027002e0dcc1ed8069176e02ec042809f171e1a5c0528be517ce08e411f83fb17860d2407186d0813f03cc0208183013e045411282a1062d036e1c581170872009c00b806508762f641b983db0efa019c5d4814d01e6042c0658181098205e45c7804103222ebc0cc819d062a04dc33b8df90132036c326419180ca28cc174818d0c5505e61c58027002e0dcc260877d00d201945db8067175228cc174869701462f945f3808907f619a45e1825101c61a840ce8713175d045e03280671752053423d810b0192008c2388117171e171c5d7817903221cec214873e8b8f01940338ba9029a042c2388117171e11ec05d80170b8e029c33687390f36058c3b947398f4e1e5c0b187708cdb1d3c3d3874a8b8f01940338ba9029a11ec085873b0e7e12fc214411780ca019c5d480f30cda2ebc0ce85c7022d19b60648023066d193669f8bc288e311ec033842b0f2a1344238413180ca2f9c09883ab17d1045e0208183022d152e05d81c0851f01940338ba90192008c0ce8baf031a05da098c06517ce00840338ba9178e28cc174838b004e005c14781330262137426d8beb032e18ec315854b0ade15b41ba87068a970ffc0348065176e032c05d864d0a96094412f8bc30cda2fba2a5c54b00d201945db80cb00b600946ed8e1508aa086c5df454b81960194012808701122efc5f2854b0439193606580bb00ca005c06e80e3171e2f0c0548567051518ee06480bb0e85065e0328be709b62fac1ff84dd00d22edc51982e90716032c06480bb00b6009c00b8025092a1c1c3be83730c560f6c0e08181032e0c545c7821b0106010406e8099177e1bf432d428f80ca2f9c0348bb700ce2ea45e3838b0196032405d805b004e005c012872d09ba136c5f581a507fe18ec305849517da1c1c147873906ee0f6c39481c10e82065c18a8533171e086c06e8bbf04ae193231dc065178e28cc17480c901761d1431d862b0e87204c0e0463b871601943ae8bd90c761e7c3a1475d86aa1c1a39cc06514660ba41c5828f09721c1c390c77d0c550a3e39d838b00ca009c00b873906e60d5c5ec4021851e0084383c0650e0e2f645f383a317d91c1e032870706962f8a383c391071a1f3a23cc0690c02149a1a4c25106910d2e1cb87ac8693095c5de42e78c0211e2147c2e707520e941478cf285cf0a3c01082c98f5e3382162c5650e0d0a3e1cf8399072633b4010c7a100420e2c013801706960b141b9844d069201941c58027002e0dcc2268067172e1184147875a858b0b9c3d0838b004e008c00b82c9089a1d741bb8127056611442ed82c485930d2c39082c900ca2e82334c0cb017619a41424721869601941cc839717491936326841c86970194390834b18b920760c681c08e43019417487a107161134390481386260c1a173c7a100ca0b9c2268b9918960e6462642e780ca0b9c3d0838b103a204c626481d903a0e2c0328399173201941738720903b019417387a10716312c409c027002e0b141b947b387320e7c66447a18f420e2c0138023002e12e425d84b706e6204c09187b29027008c00b812300ca204c5cf83a718a5204e1ce838f17391ece0328ba318be0e4c62c47a18042130c26f453b819a032c0138abd1ae6010a22bc0650fda115a26bc4610f4214ec3d1402189ae1ecc01087ec8ff707242c147ed873a0e7c1cc8cf88f6700841d884d68f63095c6f647a983463ad226bc02100ca34cc5f6806508af34cc5fd80651a660e545fc43438ad218aa192c027002e17b42f58376858b11343d4402180420b141c58065004e005c3d88343064a2fdc1c6845717c10d0e16280210f621ecc1c584d70fda0e341a147a98eba1ea21a1c06506862f8c3aec44d0ef9))) (q (q (ReplayFast.packedGroup 6 0x7ac3e74593909a236210bc593089e16ea095c4d1025507d614481f5042d213e42788d910af18f4449484f8c6a213631c8890885b0d9c21683b490931c7c2de484581222112423c0b9018a0a12227c26304d2113a322c04d1a5909f638f864483eb07d4427822904f907b601781ec908b0d3401a4843957a010a3adc0bd0eb51f3e18987ce908309d42d2417382e606ac08447ef93160c6c4a5474b85f61f5237bc74b0dee27aa3d4c7a918a11f3e686880d1081180e30187cf0bcd1e8e3d187ee9083046415b483d863a24323d6c63d0f5920de43a887f0636224a3fac7f51d462192418ccf70ed233ea413c397075e2f1a0e2c6050389086e20385930435208622885e309d613b415c8813823200d2406c299053600d23f6c31306ce1fb23e7c29d1019132e3e786350995203614f80348fff16942de47fd975a11845f647f5863e0c8c43b41d783ae010a3f6c11f0fd91fbe4ad832312610a5e15d82b9052e0c123f6c11b05720a6401a47df9a2e17fc18047cf8fbe1f3c46c47df8fee26e417c88f88f9f0bdc43047bf863a0c7c48947a98f5232123d9c31b0fdd1ebe17a88608f5b1fdc08889a08f5305245e944cb9122132c3e947a7929e0c8c49247a3863e0c7448e47078e0e215c42c82f30f791e8625d85ca8f3f158c30a862a896b12d41ec40b3839202ca3cec4bb0c551e6e3cd863f0c7220323cdc7f50c6e1fda3ccc7990c7218dc473479991e218fc47447978ffa18dc40047959322248409987f0877338e41dc4791826631f23a7c35d0e9d1dfe180860e8efb176469e477b8c7223aa3b9c9d70c72265a3a1c9d90c72266200bc743002d1dc62ff868e8ebb17ec347475b818213523a7c35b13751d2e212842713d11d260088780826313c4098474580b20dd4244c03303e110a6244842882f7093c0bd46ed8dda110a326c1df10a90a3e326828e8e871934361474189821cea39fc35b13bd1cf62ff82ff0c1d1c1e38382f505da1efa39dc5670b951ce60998c7689cb0d742724737809e049a368c2730e3117d608886d088ef17d421184768e5b04740f582b88e57072c2934729881e0f4a390c4e7079d1c5e2b287aa8e2715941ea40e781ce0662388c01d00660dca385c7ff05ea2662046c08d01160662383c7c305de2192381c5650b951bf630184f30bcd08062f085d7040214aa37cc0d101820702272c4e50df21c0a37bc42313e91bce2b485b88daf12e426f46d388c2306a368c6f308891b3e25486cc8cd3044433487028d1b18942ad436d87aa11441b6868c8d9339cc2df46a19d0a16fa34bc0ef0c860a12347c4991a7919d6175860e8cdb056c20a45c58e061c142858507054e171422146698a0e1112332c3b7009a0ef2330c2750b75196e61b8c2d0b6630e232bc26304451946018801f024d193628387028c7710441378223006628222e3c5e10baa11ba2cfc4110b41167627385858bf614822bec5770afe27320e2c4330bcd065e0cb81c48af31724315421d843a27422b0c37d18c5156e24c84de83d30db40f483c88ab306a40e0455783a609ac11145558c6a1f7a2a5c19f0cc902ce0cf80b28a77187c33a452981d601fa13fc25304fd1236071848c880b06942024189881606221a5c39f0695135e0d0871689970bec38544a788161b4a252c2670d9d121e2b385be88f309642ad44718806156201cc0390aad115e0d58140836f06dc2be41bb83761612225c0d90aa910f62af868e86ff0c441bf442184d6108221dc5190605039e07380a88763124c26f43ab805e006c0f943618396081a1a4c515001a0e021a1c5e30a4d0c96274855f08a10c5e06f83038cc215e2164c1c90e210a3e1ae86c2851712dc20c4257873205e211cc21d139e15d44ea421d8af615dc4e54197832e34ca0e2c19717f20eac5fd41978fda0ec20c8c35d06b622520c6c1c504ba07e2098c4f30069045e08384a5066d045602283a309f20d82072c2850ad20a32052c0ef03820a14146809f89760c541a140998396082a02dc59d01a6167a020c2650409008628c80e48023019c032801100421dec5d54021813e004403383990e79004604f802107260e641cf801119d900860088706802f109421e401180220e2c0988117013e0084085804102921f3c02d801700d201945dc85130dee136c3ce846117ed005e0a4838b00b612543e7810b00ca005c3cf86f709b6135c5fb401782920e2c02d8495089614ec1928027002e18ac04c837509ce1ca42288603055e0c0a04cc38b0292016c24a80690132149c277838b064a052402d844b0a7618ac22380cd019202ec01384db038204540c68d23082a282204cc53b064a032405d860303821cdc181405b8a760c94013801706ee0dcc3be805b09ce1ca423c860b0935016e03480650f9e016c2898bb880b71e64088810f0e9101060988529092a045c09885290c160e2c04f8027002e0ddc394848f0e550046008809f072e0e641c583250262019429d8041172a0fac08a404182620e2c04f839707320c940328027002e0dd45ca853b0176005c054856d0229004604f8131004203cc08580410322004437b84db00b60e5c1cc806517e61da41ef84610f21016e26d80dd0126020c1cb83fd0732032c034806500b60094691856f0ac208745dd8bf317821da41a38257014a069473b40118042027c08b81310322) (ReplayFast.packedGroup 6 0xff411e808b0bd617b402980f915a20b941bc867d004e06040c581930d422a745358ad901ea00ec25081a1048a1a140b542e58bda17bc1ed80a3083604a43718a6b1c1600ec03a40f980a617ac2f680f8836708f456a418d847a038456a41739ae62b1a07cc34d07d103661ee83fa80e717a42f783070bde17a4265847500e603845954073804600a406c868900e611d42f785eb07562b1401e82250062006c1fc85eb0bda17bc2d381250cde060452b80971656198c256841f07160e941bb8b2281b311d42f785eb07562b1401e807301f22a2c0118029005e17242e885ed050208940688125030212940c982e5163e295c10180d9012e2b8c32f82c71c2a0632039c023005200bc2e485d10bd217bc2e7828305020c1c265878f0f7a188c0848a8b00e603540b981b305ca2c7c1018523058e2b8a039c7bd08ea17bc2f484cb060e17ac1d58ac516560384018801b0bda01cc1bb8b230db62cca311c0ff0356008c014868907f217bc2f484cb060e2a9c23a8b2b01c2017407886210c460a0c14087b68f7b11d42f785e909960c1c3c78b2b01c2017407880290c42188c141828102922a2c07f81cd03562a9c1fc87b7838206040cc823315f20ce42fcc54b163d01ce23a803d07f201ac018801b0bd617b42d3838b00e61964256841b07b617e23c7c5e90bde0c1c2658a728edf1ef43e381130f6d121607083ad083e2c6c039447580360a0c68e878c875311d444b408185060e2c24283a916ea2d345ad839f010228e21d4c5e90bde0c1c3b783a90bd217bc2658b328edf1dbc3c6c5e90bde0c1c2658a2a8f1700cc00f853a8edf0e2c141807e890b0e2c24283a3074a08c4520448587161dbc0238485072e0ebc519476f8ad216e41c586210bd6188c2f6828305021e2c1b8876f07e609242a8834d06ee0074111478b87162d541d7807f14611dbe31085eb0bda0dc402c83f3069a0dda3b5c7e10fc51d9e18f883c8ecb24e44b7831b13411d464b9893d0636268a10bc6391111031e2ae8216802300442ae85bf0b721b242c884db1a7a031c36243d1900218e43f843cd87320e345f142ef81da0202118c0ed00fd086e00e803306ed03363e186390fa900460328011019a065c26d80650ede20c4012cbf7073e33c2008c0250c1e0bac00880cd8ea21e3a012c4c30d72032405d855d0c2a175c2ff802509720f342e5821b0382004417783130ece1d94262876a804b130c35c87d1043600441758d170aba033401387d107a200942df421b8f1e1e2c262878c804b175401284dd0aba0d8c20386150b9608c410d47d18bae157430a84af0b96105406480bb1039023608f8313097e023221fc425021e10fa0f9c019005607ca3e6c5670b711f2e115822918851f262b78d0a8f7317642f1852082f30e7c0bc47ad862612ec04646138c261eb45c3822717151eb6114822b17690d0e2ec83428eb3301427c8c108eaf12bc1f647558ec218e43aa461397122ecc1168bbc8bf30de41dd459785a20cea1b6c56b06d915562b583d68a73023c048861281d3092407480a68a6b350426f4485948212145ba452f81d601ea291c5ed0bde1f5c3f381130f7112161cc8b62837320fc2914157890a06e40ab85e90bde0c1c5994485890a17a43e944858bde15542f686350f590fa61f48378890320d4088881e88df1a842dc41b9837217a42f687c91156121445c41b988f617ac29c846f090212143e287cb0a6a14bc3e881b90f9911d642d8113102d11be23d85390bd217bc42f81110fa506e62e485cd0a42173c237841308ea06e430f859711d6019c08586210c4617b42f780d5011a17e229cc5eb0b9a17242f485ed0c3e173c3ab88ad0eb222cc29a85390a5e22c444b88af08ea148423781b90826165c06a88eb8b7e03b41de42d381c60b4a335c5ed062a19aa306c01d0c1902b602780ac91d300cc10148e78ada1142350c4130d41238e2f7830691c3017402f8063175108d611a828691bf15ac1ea43b5897e0ed246ec9b112ae0c8c496443b881610ea46dc35909f5232624a8d3c90a7232442f81df10a5236601e807091a700f403941d58412081416b81d4805b00b41ba48c198d20e6463048bf881e1c7245ec39918790b0e00d82c2861f0a5418748b783720512169c25505a50b0e018837485830b0465182c719750b0616182c11949158e18a85630f4122960e9826b0405012602481269147003400985828b1b10342c648918c4e16fa394c0f902850a9608982a487f70fec20d43b1896e0ec21a9c5e1082a0fb41a987288e6b0164422431784a20c5a391c1a902ed0fc62b3856f050d04b602e812c843f392c1f8821f0b9e188420a421f8b6e09bc2a8841107e2088c10f803304621c8c1e9411587ba0452399c403068e0e022dac1a50b690bbe39982ef05ea1db2399c73305da1cd2428c0df00e91cb62118462889317b42f3844905711a9e42885670cf5076613781d90445156e25c855a891b0954246463b86261cb20f4c56f03d10fc62a8863a825712bc09543ef87e218941f7427f84a638f4353827e911b0e9401f807290fb015c69b812290f7012403e4879862218aa350c2690d8914ae35085b88843108429548698bae1764084451f8a3e179a3f6c42508851f8618e87e086df0dbc3f648638b1e165c111484d83520cda3f7c057024d1f3e3f789b88b77)) (q (ReplayFast.packedGroup 6 0x157411a4261841e09340178203036e096c604855304c2303c2b9820f049a00bc16e852104090a7635b80d483b300bc10141b7841e06dc60f825b0aae302209ec33d027906de107824d01e200bc14e84130822305c6098c1b182a06dc10582bd069a076460084610b6a0cf6695873283b300bc107824d036e082c5248a4702060b8416d8c0f03b212120dbc29d0a1a104460a84131836304c107824d01e200bc04e822318120964607833d036e0af42028c00853b09340118029005e027406a82230802302212ec51d0a3d083e603825d041e303a0a0c09d0281080614e82010df9121612c8c0888f30de460e41ad813a0cea0d4c087044e35720cdc3af1839038607081f2813b304c2428c1707fa066c6038015035206bc0d68b851806306c60780e108c20272112c6250b7d037e06f81f3802a2e120cdc1ab1802033c0cd8203057a304c00a8b85035206bc0d68c030d4a306c60782250b69066e05e801d1a3a2e140f981cb180a00f40e98c09010e066c0d68c0f04b2307460b83af01c20ffc09642258cee19fc6f78e7b0922070c0e581d3180a302423c8225044e34fc6054491840a14346098c1d08120e7c23a448d8816304a242c1ab180111d623083868897003460483890a1a1b7220fc8a5010e302220ec2bd0405100612782fb81de302a026c3fd007a0ebc10f8659095a03842d8841e802b30747278c17180a304c00a804d05f5038e2868c1704d630240438265181609cc60f805f049a034c06780e3080216bc52d8e77098e35fc2c3858b0a8618cc60a8c1b09aa12742518c030d4a07fe1868170801f068c02f82c707f6376c7038e15001e07fa1fdc00900161d321f4cc0107770b6c60743b787fa304a022c45908c201121d4c1a5034230040b08c0285a320246ca83a9057a0b6c1688c01181a053c09d43a98652304c286835f839a0e1a1a2cc19181a0d7c0ac86070fa50bde6068d8518090b962a082228503144460e41cd8732305a038c08704b2376a01bc3510d3d00d60348a49148e23640388c05006e072c01f803506a2304208ac1590229071e1688c0c822b3a0460c40f78a26307206cc0eb0d6e2e141a6803d043d01160a38c00802b0d141a683fd0eaa0b9400a84f91816038c2d980f70a26301c13980450702071c2088c1501b21a2c08a41c781d601940e680d5180206bc369404589f201141a286c70922045460a8e7b0cb21b34254834d043e2e1417280150822302c2d981c70a79087e0708074838f143c60f8513180e09cc0348e7b0cb2374c3aa83fd00c6038c33982f7170a03ac06a819b035a376c1298c0e81ef0a041c14015809a30641988c1103c2301402282e500ca1d543508c1b04d20d14075834d07fa018c5248a47051a02940d481ab1806300404280f708c20e043638491002a04540e38c15043e3022172c04d18320cc46088345183e06342d48c0b03c20b92026c0eb08f601341db807e809b013468f437981c616cc20f434d87320e541c68b8505f730641988c1085ef022460a8087181206342898c1f180e15442ab42e58a1e30443ac83910d360a06367853c848b018452d85830096004c1e54233810e1fea114c5190816374c70a8383002600820f9c1af183506ce60e818d831a12342d780e3072e0ff40d986e3083d06ce2d7850f072e145c31e853e831b0e5c2d780e307fa192c354418383361af40a241738a320d14205838882d705ac5ef839919d105ae1c6839317e901ae035816b05f20bd44cf416b91ea0bec480415791ba260c18d89448253250c4d5831b12f903e607c892b0646255207cc31f063a245a07ac8dd063e0c7448c40f381b61ecc3fb40db8ed61fa204bc7a30f9d01ce039822b044e3092039cc21045231c2035c8050fb60bdc3f940498d7e315a01cc03918ca0f8460b403987c60f7460a4027804e1e342f485ef060e00e431085eb0bda17bc2b4808114e607845628049165a0cc406180f900d62ccc59583f709f20f8c4ed8803022223fa024c039010229cc039815708b2115c545845b164900e603985ed0bde0122013c5e90bde0c1c01c8233004e01cc2f485ed0bde0a0c14087370f1e132c06d8a8b0b4e052401e8b2b01c2025c596848507fa2c9206dcaf9011601740e681ab07f207040c0818b16562a9c19c80e101ea17e204bc4db165e0ffc06d864f0dbe025c1ed841c81b72cbc0798d9501b62c9204bc5eb0bda234c446838b06e22c8a040c5e90bde132a01cc0f90102025c1418225007206042f485ed0bde0c1c265812502d61e3a04bc12901c20204013803d0506089407c8173012e091432f41738bde17a426583070bda06040e081250f1e05240d58a8a82d7060c2ac8aa6804f020401380f90252009c01d822f0f1617ac2f781f300e60a0c14082250b4e05cc0b583e300d717a42f7806a82d703842f485ed0bde1b942258663060e132c35a816a82e703842f585e90bda17bc02c837907b61b942258663060e132c3f7816b8f1e12b40a4841b15160fe40e641298bd217bc18384cb165503e62f485ef060e132c52b406b860e132c591403b8bd217bc18384cb1589009e0d9818d047a01ac03985ed0bde0a0c2d38acd07321bcc01383bb007603e4535804f025103e62f685ef075100ee11e8acd050206340d983fd04662afc02e81810316064c54e8a6b01ea152c0b940278732) (ReplayFast.packedGroup 6 0x83c07f40af841e02ba084c2c70666303a057c0211802010460380ff058e303c05781ac81ff304c2058021180206740db80850082301c28c8580815f304c2058041180e14640108c01033a02140db82bd041e1602020c02f01fe02bc06f8041181502be0ad80ff021200bc05781888213304c0108023005200bc04e83f90816102460f8c1b04e6082c06a829f021210d4219875a833f136c60c4189982600846008085033a03c40db8e0708b6060e60c846102e7136c60d40ff82b6304c0108023005202740b9827301fe05a61fc83fd053903fe010815b02e609cc107851d180206740428c1300be06dc07880310036008c014802f013a292452381691a5203fc2da87151836116420984d5086a180c101417390d21ee429085e1021105c615e81ac82bf099c1368c0b1812037c119406180c23042081c851000a07e2080cd7d059103fe017841c8167381c057c2bd040d026e5c280618ce63072010cc130136008460f8273180e01841378c09039206dc07b81fa80c3026c0108c1f04e6301c03080ff180609d4607826f18120c340e482691816037c05780d3010a06dc07880310d2a38546f78d7f1bb608640b884030a820402010c1030d2a026c0598c0b04ca301c1318c0903920084609410381fe300c04d80b31816099c607826318120c341328c07039202bc06981b701e200c46f78d7f043205c42a08543020312745048c148167304c07f8c03013602cc6038271181e02bc06f808502be2e1402e840b0202303419f82d3182d040607f8c03013609c4607826b18120c340808103036e00bc16a820703061f020afc09b017e1922059c0df0166306c20680af00c203fc6018085036e376c6e98e3d1ad6027460985190042160400982bd071211640a240b3891a037c0f980af00c203fc6018085036e376c04e8c130a3208a42c0839d057a16b460c40af813602fc07f8c03036e008c01480af0342067c60d8c0f086e00541388c1f170a301c60981cd0875026e60980b3183e00a4011809d02be035404d8c07036e035c00a86b702cb0d3421d8b84816700a4011809d02be035406b80b3181e026c603806101fe300c0428103020206dc5248a47031215040dd8c1502e609542f3854f0676302415e81c908aa1a5470a8def1532376c10c816505c105ce04e80b302e6303a0ddc54d02e6179a0c4c029004602740af80d501ae02cc607809b180e040c07f81b7006221042d0850d0b4e304c60e8189182a09841e983db0376305c15e83fd072e106c2c481fc831300a4011809d02be035406b809b180e06dc20180150d6e0d341818b8482e70b7c19d415f9826305c04d8c07041e05cc60483f90166303c03080ff180602140db809d02be307c2098c1b034238f46b585ab08a9057e0e483f901fe300c0db801b0042146434e82331cf606840af8c1b068e103c60a417387f2026c60380ff180606dc0b981a11836104c00a8c1f1826305c5c28519069a0c0a0b9c3f90136301c03080ff180602140db8e3d14b612ac0258173183e304c60b81c50a82062460e41c5805e088a0afc3f901820e0c0af8b85071601f20b9c3f9005e104c2088c13183630542508347038902ce04d8c0700c203fc6018085036e03c4017819f02e6083c11a868701660fe4209841114b6304c60d8c150096128426b8347061a07641e540b3846a1a1c0b9820f01fe300c0cf809b180e02140818101036e00bc04e8a49148e02cc2868c1304b6302411181ff0a82154460d8c1508121284122425b833e06dc078803103920c3411987b102e2100c34a849d182a37bc5048541043107fe111854f0aa2179c3ab82e4816708d43438173041e03fc601819f0136301c0788031005e095414080b3182a096c1118d27181212740ff40b382e60a04609820f01fe300c04281b7033e026c60380610202040c12a8a5b00960d1c2d28061013a292452385410796127417285e70a9e02ca172c46d09a90a060b9820f01fe300c04281b7033e026c60380610062040c12a8a5b009608d434380f1005e306c1408c150942135c1868c0904460b862a083cb068e304a140cc0304b6098650483d30966105212dc0610a821544059c0b318110956609824d87fa305a11ac20f01fe300c0cf809b180e018404281b702d20edc07f8c03033e02140db809b180e018410781690052008c04e83f9053905ce107817283b315041118c0882e7307c07f8c03033e026c6038061010a06dc2468ddb1ba6076422c8c1302e6129c608838b0c8a07345c241d981fe300c04281b7033e026c6038061091a38f42558d6b03b2306c14086330136301c0db802f013a16342a0822318120b2415e814483b3123460988b70136301c28c80ff180602140db819f057a160204dc0ff180602140818101036e02745248a4703b20af417082db05aa179c6078c0d033e304c031820504ba13bc60f8557081630241078e3d01360cac19f80a51815083e0708c16838b0b941e54183948e292412e8c1f08161434042809d028a30741cf832f0342060c60d8c0d08d2056460c41b7849a00bc1078203046a307c60981b7041e02d4078809d1492291c15e829f04aa143428e859904ba30740e28103086a300426a8c1b0b6a19fc73d8475072e305a12ac20f049a08160178204846b06dc107824d005e15cc12d82551812302c13082050ce2)))) (q (q (q (ReplayFast.packedGroup 6 0x304435b800d010e30240e98089182a000c05d8735180a002400082bd000e30040d180d7002a2e1401486bb007e193c6ca8c130b6a05ca01fc015170a00d600180d7033601d2014c1351aee2362009c00305f6000c35b8015170a0e940098659095a11e2009c0150135002e0038c010346000c06b8015170a017428a864f001e013400580611815003e35b80028017001c60081a3002a2e1400180d7057a02ec05c800d1492291c0268c0b1b72303416682d70016301401e819b0259002e0e58036800b0af40038c01181e068c00180d7002a2e1435b80ef1816304c1cc80050002002c3298850800f000c0778c131816003c603825100961164003864f1012362c01480f703f6004c1c24029800e193c0078c070096116400a8b85073a306407b8469010a306a003c00d013a04fc00a8b851816003c603804b08b2000c06b80bb017200345248a47057a18140038c1b08d611a460c839d005201d403b8c05007e01140e780371821001e1288015170a000c20486b7069a018c08180070cce1a72007cc0b0096116400180d7017200545c2805d001a027409f860505b60b5416c8c0f181a094c609800f0c9e00d408a8c1b0812010435b834d0bba0004031400f982600545c28c0b013a003409f82db181e094c02584590006035c02e8809183a0e7c04c800f18323a0460d840900820d2204cc09d001a04fc16a804b0c0a116400a8b850a1a02141a28e81183502162048809000600545c2838707321ada001c0031825011600a8b85001a02740ac813f059e3032001cc17010a000c6038251002a2e1406f839907fa03dc181400580ba14546ed812d0bba193c70a800500ee04cc0fc4003800609cc60f8085182e06cc6094003982e01a404280df002a2e1402e809d183a1d542d983af01aa0fe404c8c13031a307c02284130822082c60d8c15057a0104044800318020b5416d8c0d04fe303a001c461027a1ccc0018e7b0cb2018a04ccc1d182614341fc8015170a0ebc042818d183e104460a80a11ba61b8c1bc4085981601360268c1c80e3098c14640638732087a026c015170a018c2868071180e1b64602804d182501c603185131825018e03880850a4a099404e8062810b021460386d9180a304c00a8b85009b013460b408580e2307c00a8b8504be083c609840b073e0c0a038c09d04d2018e5248a470149017e12883fd072e144c1bc86e31ba63854316404b801a0502022cc1f082230542098c1b069a0d1c04481c300c603841fc800d013a07dc0e581d3180a30241278227009606a471e8ddb02f616cc3518dd3042a0e041c18545008a117c22e84610422300418483ba80970ea4020c1a5034e0fa2007c04108f6003404e804b181a003c35d82d5027d003e006800f046e3002007c64f00be303c6ca81a3001e0af409d845b1825003e06b80bf001e0edc35b405f817e02742cb404b9816010432a849f08f602fc175815904120af417e833f181e0b741a24041817e00a436a8c04805300f406b80748047003404e845908b6300416d8146804313a41e4400f80ba0ca404c8c09180a021c12c803d1b1d0036609824d004600a404e800d1836003c0108c1f0826035435b8c130082301c1a680290046008460f800d18361a846058015170a03dc18b4021982e304c0208c07041e06dc00a8164801f01c40208c071826008460081b7041e012c60f8519001e303c1338c0b0366305a025c0710082301c0108c01036e03c413a826f181e30240d182c70f4901060068c1b1826008460080af002a2e14020850d0042300402f808504ca302c06f81b704d630240438271181e068c6ed8dd306be304a020c00d183602141358c0904e6307c04381b704ca302c06f80211802017c1388c0f0346296c025804101a603c4017809d065a02ca020c0411806304c24e84a308e23052057c45b033d02160388c171826008460080f1005e00545c28399040a14341c386cb1a52080c15e870d0272303c0a781c680e3304c0108c0108b630640b9800d805e0214603807104e210740428c0700e209c40108c01034a304c23080411806041c08281b701e200bc5248a470b6a19fc73d820f1c0e021c044800d181230541c4850d0aae082c2a982dd0bcd01c66078c1301e2008460080af0b6a19fc73d89b3010a301c0d2846100be06dc1078e0700e2112a057c085180e0af40108c01034a130c0208c03020e00bc103820305ce038a042c021180202bc1638085181d02be60980af183e14640108c01034a11840db80f1041e0fec7034085810a302c60980af183e14640b88c1300423004078826304ce302460782c7020216d2057c0851816008460081a5182611840db80f1013a09a410780af1c0e0af408440af805e021c0448c09015e3052042c0df004230040d28c1308c206dc07b8084815f154411140858a36228c1c44041808202bc60f802300520274134820f149e02bc60f8021180206740428c1300be06dc1fc84110826296c60a8c1b182e39ec1a38461069a0e02020c02118020104603815b058e303c15e8c0b01fe06b20adcc0b01fe037c0c48c13004600a404e816881ff037c0578c1f0082301c0108c01182609d460782c7049a0622057c041180e0084600819d182606dc28c840b015e056c60580df01fe0b1c0af8c0e82b702bc0208c07004230041338c0f058e) (ReplayFast.packedGroup 6 0x22f20ecc5e10bae07620fdcdaf0a5e0aea0fcc5e50789075e0eb8bcb19920e6466141f78afa275a0fac0d3135d07ce10e89d4831304f46d0416b896e0ee41e3411586b205aa064c6170e61026e1e38629057101c608a807101350236064808d06ce06220e9c2490cae092a0d1c617095e01a20d0c3c30a061baa071c37f0ada11442f1863b01c504b62f7812c820317cc0804089805602220b2c16502af02340ab418d811a06320afc4bf02bd067e27581d280df187430c824b00de0922044c01d011106260d181a082cb02340cf4157823e05941da81eb031100ce019818281eb03d40ab41478ba2051a0f2c37b0aca09f42dc41a186260ad415d811d0341076e2de8e630a4900be14c802e83b31cac0c1418983ca06220c6c4bf023e10b40af8419085e06320bcc17906962f641d18be683af209c5e4839f1981029e25780a6839b17ac27f81cc83a70d942aa41a7834e2252096c3130f3904662b285eb0f9a121c25c8119025a10442958325047600f2096cd2303ae08fc01f41198f9a17ac16287170b2a04b41b2803f0232210a07bc0f70085073622385e68233159430d8abd02320dec1f9823d1d5d072e257862a839300cc00f81f0838f15742c785b881ef0c2c07b41c58c3e16fa0e1c3bd0cca34720ddc63510ad06de0138eae836b03bc11284de836710943768e3683631d0c31a863d1335002625c8008825316642cd80d480db04a4490812900da2532094c12906361d9c49941ad80b206220b9c17311e60bcc3ec4037855600da0d5c2c3006d06a60d58144834f021c050814f034e06a41ef83dd185d06a665e83e31861028605087b507ba0f8c5c841a7986633141f08cbe833321340cc417385da219a04dc31502e500be01782b880cb019404d408980ca0222098c065026102160328084806f019401b40e380ca038a0d2c0651089068e03285ba83430194406419f80ca0dba0cec0651351066e03286c483230194341418d80ca343206ac06501a906260328cfe83070194680417d85e6219a004c56f001105ee17c82f10fc9058e0b1843f0d220c3a0b9c56f014609220b8c9bf0e9e271a0b5c35d131d05a6032811d102501c60778070814302845c64165823e00142f283b482bf047c00285e50831056e23e8d3882b3232424a85d7051504de3b8830080cb1d7c31c8064822b0c54051856f0495032e375852d09c61ba2064c11f06260ed42f282b680d315a40044067896e137a032c0650c6a1e22032c0650196032403480670f0e04543a487810dc21e0c09b85fb0bfe0cec3c2876d06fa0b0464082bf18e504de032860f0f0d04563c3854900cb1e2417581370e92019424c8114826f18d43c340ff81fe2fe409b8cf2828f178c2ec85df0bca149c36887b881ff095c07f8bec82830ddc1b9856b0f55021e37f808718520f8c64c413f8826135209ec1af09bd04ee09d8bc502962e6a09dc149029e311a084cc3b18f2054c5d341058212041441441398c9a218209ac7cb0001035e25784d307e902ee06b80ba825b189c38b823b0b7d04ae29884e311b504a63b38964805b006401641279736054461d41198672099c3304115877a1d22084c277020b041441683231045041e0838481021e04344814107900e1eec08987dc820b0c7418d8824820717f4218812b09a2123c0d8847281f303e409440a7814e0fb2080c427098a118a025c533009503fe1cb83cc81ef35b40fa40f38c2a158a078c55f0c8d038e1898820801b00340b5839d072a0e3c5ee400d801a038c1d383a117cd038e67083ad17b100360068ce281c315a433540df85e60c6c14a82ca81b734ec233400d801a33ba06cc37106ee014c69140d781ae28342bf8a1281af15dc2bd8a0a8177284450c8575142d02e627784f30445026e23785be80e7026c0398c22816b015c2268d37024d02ce24a8d168053138c01440b18ef62392010c55f004102be2db862a814f05dc0be81b507b102865ee83df17b5021e37f8c8a80eb01d404388a6813b0c4c3d0409b812601cc637822d18e900be00e802f0245026605f8642811300bc019871106da0dda043c1db00ea0d5c44d4085823a0464098407780ae18ba03ac19103b501b618d83231335015602a80510331018e02780a680c317bc30782ab0bcd01763df8926809b013429685331135013644e85371189012e29888c6808b00bc00d81f0808312f439d403f8ace340a01ec6150d3100d61e783d50bc6189c15c402986ba13ea011c11d0571005618886928027004c61f8c7b02a62eaa009c0131742053c6264013829605245e4400f8bd61d8a006c16b074a2fa2005c1130e5e1112004c5ef10f1001e2b683c8800b0c4c340400381b603cc18f83230fd50006000800301de302c1298c0f049e30241288c07016a02c40038c01002a2e1460980050c9e0b440118182800b000c35b8015170a03bc6058c13073200041298c0f04a2301c0038c0101ae01dc06c814f05ed000612a8001000602fc04e83388003000c17d800301ae00545c2805d000e300460781a3000a376c70a85150c9e000460382c70e8e040c007806d006900060008015170a002401e8c050396000c05f82028013001c6008c0f034600545c2805d0006035c00285150c9e00fc35b40058002001c6008c0f000a301c1638752800b107c000cc0f00060014603800b0026)) (q (ReplayFast.packedGroup 6 0xacc1568305000e17ec008802f002a046c0908130802b007c00a8daf01fd00be15980f10e4100560fb806d066a17bc01f801f005e11ec00a85bf0b7a15a443180b1015a01d41124015805e17ec2298527002a16dc2924015838e01b419a802f0bde072c364804f012a02e473680b1044a18e402d4011860a0d04003400d81a61c6a003c0070bbe18741058335042603a417440078eaa0c14003801500220abc15980410e82003407084bf0e8a12541e3400d802a0044157830500821d04003837105660aac29785ef001a182c04e84bb013e157402a80450392014407f816101ce05d408b83d103160122006c01500220abc18280410e82001c1b8852f001a010400882b3055e005400383050e820dc42f784bb013e01540b0804c808300441578015008217bc37c809909ba01a401e86970ffd010600882af060a005400385ef00be026c02080710e89026e01f837080bf0044159852f001a06a4036833500bd00c61d78397179d00460188305013636bc32284950021026e1828031092a018e0cb80208063001c00a803106260c143a0852904660082018c0150062026c0108015000e018c119409b80420054188809b000e0024119409b8ad2030c03f82830495025649087f1129a263c41581631325017e1e8805f0f5101c625b806880c71a5c243405f824e05540a68ba680b727240b789bc809b225c3e28867113201d4099847d191d00c603f80ed00c500864408639114100560038305002a00840268059056600b40e4812303e207440188d3d0bae08da016c2ab0bde078c016860b0f9206aa016c5ef0f9200b2026c015000e0084182804d0626191402d82b9053617642f281ff0bde34f431581ff02b20dc41f583e70332136c25a405b8bde0ab408f805b00ed0136189830500be0ae414d8143009a01c40ac8370809b0a1c026405f83fe0c4c2f782ad0e52047c03b837104461f241f8804d8f2e212c44f88671102226402682790e71016e30581968063182c2238060802b001c0fb80150042191402d805f0129006e00d8030812b0cd40a480950439017e0ac830480b7191400f8196809707dc01bc52f01fd008629480ff03ed0056025804d119d00460fc809a800f00542b2812d060a005400385ef0022182c078849500420abc0f582ab007e1972010c205064a0792008c305002a159469e84b10baa079c0108011018e15940da82850b7d00862b284b103ce079200ac0070c8a0c1400a80210c16038c304808d0e2234dc1038143006e0c9402d8335044205a402f821101ea01743fa837d10ea32b41638c968043008400a8007060a0414280809c820b0c4c3be82b8804300540c680070566038c1928645011208840cb8168802b001c18285ef0042182c0788205002a157c19282af03d60aac0e6862b0972197200ac00700420c14078860b0bde125408282af03d60aac00a865c820b016c3228089066a08840b4805f0422041400180f5043e0174087856082d30cd4143805b02f201b44258ca11962089c65a40f18bde0ac400a81f2812b0414001810f043d017e12188cc8043001c322819703ed001e0108007049a03c40f280ff01e205e402d8007050e00d41b0833500da337c66e8ca7196a017c66b4021856605a415980211b5e0f5446f87130ada0a1c02d80ad01fe05e40588817113e025444a40158ad6340a003c01503ce178c003424f90ca04cc442424d9b5e14bc32280348093012444a40378bde00da012c025106105b6260816c834b06941f9416582ca164a09ac165026a164a124c243048b235c31c888e848718dc31f8892847f19a43bb422d91261ebc3ea41358bfe19d2000c001026a08b4622423d91f61fe417a898c84730a3c10042378c220dd41e24235890e08ce1b880fe845705bc39f4229819e03442d242238ba615e210cc0c71a7d074e1b4816a809f013c0e941658c6a0592100c35d088505ae249816a82df0d741ac89c080c716f40b7871e809f013c03140ab844202ac10041cf82261bb415240e980ba01b41be80f480c703a403180bf044505963a58892815312bc20a405180aa066402880a882af0cc4314862701860fda073c1cf09e9015602a80e6811b0594046818d02ae0aac0e64131826211220b8c21902e107f609a8c40829323045d240a1892612dc09d408789de10843584049809202840a48086803f113400f407380e60524309401f803e07f209dc13d038102a60548198821304ec0844225995e327c1158c34815302a405e83368423337c66b839f17ad083e108820f19960e8c669421199aa084466d405d8ea2017419187bf12a1009601283af0ed22faa10ecbd519b60e6466a40e981d2090a10cc219043a27b210fc7650f4e0c7418f8910843b0d5c1ad89e284330d641ad89dc842b12bc3364211871a3342107c397072233320bfc61502fd072e30b81ca812b025432d420b8a5e36bc15c420999220e3464a40e383ce038a102c01503ce178c47341f3889a21f20d6c1ad03e60e4c1d28cd2835b33345e683991995057e20483ff17cd012601c804918a900c60188376805b07fc1b8802d0c1a047c0af81ad083105a61e7803509da13ac0b441ff897e13041b841f3979e0e345e8417982f207ca0fec05706ed048e2448376803f00c400f812283ef227c31b88a082f308e40fb40ff82f203fa0a9c153029e) (ReplayFast.packedGroup 6 0x4c07780d480270c942b284e9080e08bc2278d828007000c00986390f85004e3ea800380061ae40b24003800604d417581650a92345c059860f0bf611ec2eb85f100260bcc40a88851116220c127803d0dea0df421180da802704d4009886d102221c443588750dea0df408786e70dde1bc4284872d02020614261821510dd004e09a88668007004c001816480270594175801301a204d435c81450a92030401f8627004a0074018803d826a22040be87c4804b0bac30785fb0baa174c0598d170a921ae425d833103f600f4012403f82ca0bac30785d3013a04d4383403d826a03fc025807b10f60f3c020402583ee1d0438183710091004e09a81f4800704d419a82eb009a152435c81350352004c00180310f89004e175804d0c1e345c2a480b3007e1ae409a80250026042402e80f500da0df40a98775173d009617586b90a9202cc68b847b0c1e00fc02681bd037e136c25d81810be2174c2eb85e90216064c07d8195015200940fb803d0e821c0c3538371034d009633c8135004a00c402780f4806308740188cd3073e2f42027c0ff06aa238409a805d043e108c1be84410dce1bc4233814f025e1ff45c7815f17ce2ebc299808301ba09fc2a58bc3033a2efa026c2eb0a9214a2024c13502e608f40368795132a045463f4041826a0104107814b01ea03e4298804880970cd4001820e809331a4630838d0662316a011c3130045011e05f82690371011618a879e807f17ec300849a8073206442e810d0f8d00362ed81e9001a15b40cf88e707ae0dac01c8df1008e0dec1448319041a16cc3b9839705d100e630e803900fa0bbc05f827b048d00e630b85db0ba6185410680f714120ba418c8411072e16e42908179064d003626083150bd605fc051856d0b4600e406985eb062a0464006870104f605b201cc3150ada17ac064867a806f00e401083bd1c9e137c31480370a5238e415c85d90d1e0a5a01cc38b0a52065a01bc1bb009600fc0ee804509be12bc25d80670dae00dc27b81710072012441989e113ba109408984430dde142c03582a8809300e403386d7008a00dc27b8171007e077426f84bb020e012402682010b82171427e404d937e0134382850b05520a9c09a8291126d0136361812b13e2163c4f740498dd61bbc264850b0b8500e601b803f03ba011426f84af00ce1b5c4828901120623f401c8425040208e437588f70992163c0958906806f00fc0228037009e23f201cc06709be12ec083403780ce00fc0ee804509be12bc25d86d70092041c01f804500ce014436b806709be011402a803f03ba12ec02689bb105e049401b82a90d5e14140c38093002e00e2026c6d700ce137c257804500aa016c01f8357009a1bbc6a184831009016e4f589e106ae270a02ac03f008a137c25784bb00ce01544f588391386044c02686ef088a120c405405580ce00fc02284df0976041c02686ef0fda01464df804f8a5e065a026c1dd0a160aa41538135052221ca024c171107627ec4f684250226110c377850b05520a9c09a8291128100fe36b806709be12ec02280490096132c183803e80971f7c69e404989be189425886d700ce011426f84af097618942b985bf064a1c4c228835505de13842e381970dee23f44dd882f137e270c4e981130342110a022c4df0c4a16fc07781c2808301040228209193501161c883971919010664a8c9307463222000c073000207f201fc12506e206ec0b88107189100de09a817b0e1500d617f8004806717ec39e80050c1d00be45f84de805b0c042ff8306802f15942dc854708221de438e837b08a21b242b285eb039608ec69f401584e6075412e82cd028d00460ef8640800f033c05e828c800b0c1400385fb000a176c19a80430b0a149c208827311d22af2002c305000e17ec00a8011000a023427380170069001600a83050022001c01780050f5a17ec0198059005a07c40b381d10a4d00ce1da85e1002d00160a38004805f0cd42f78305000e17ec01782ab0d8214bc00a8011002e00cc00e81ac806707dc2f085fb1a7a12ec18985ef0e82027c022805109b60f642a381da805f00441898015000e051c15c401d8fea20da008c305002a001c00e801709ce056400840178bf607640304011803a0aac18280070bf617bc3608007060a17ec008801d055e0aac02585ef03b2179c27784f10bde00fc2f381dd006e005c25781cb06a6068c02280a702ee03443c9401788f601b404a8639139227544e0805b002e271200ec01d060a00540ac401d802a0c1400880070bf600bc03f8d2d046202fc0608147003a080c15c85270a4a189c0ab88910172151c318402f800e051c1828007002a004401a85fb0bde0ae4313802f01120d440c185e709de00ca017c0ff005d00d62fd80350e4e022410182730b3900be0038147005d00ce00d86f909b61c8c13080d8805f07dc00a82b906221a5c448401f912618fc46b4015860a001c15682b30562005408e811f0bde17ec00f80410bce00cc0a087210bf6027400f802f023e17bc03b80410bce00cc07e84bb0b0a0134139874102fe167c2d0804907dd013608f803301fa17ec02088a5013a16140c18273005601340c887250b2a15c2026c4bb00d203cc120859f0b4201260c780d6808317bc2f08085018a1c62017c265037e039200fc5270eaa021200ac7550562))) (q (q (ReplayFast.packedGroup 6 0x390c5e88155189d007e0a68151189e38e45e8400b803e014419a800a803f213c24c884f000a17f40128014802f18e442c40158006213c2a48015198e330404780811792191465f4015802a32fc664808519810056198808b1791004e24a884e80230d044274005800a00c2005c01d19b100263b08893002a00440188009116a025c002803d109e15740254009909e002400880cd00a2002c4658013115210e41ae8021002e11f400f4021909e002c46580090026004402888b511520d7400b875d11a2138c43a887f052a11dc00fc15d1175005e066833501060dc400e8cce8023213c00a80091152002c4658013045a218400f84bb008a215400b8021116a00440274021801221840098020802f213c0058015119600244548861003e12ec0228855112608b43ae88d1002222d4017803c8023002c465800911520d7400880cc802b005400b8029116a213c00588cb001222a41ae875d11a2224c430822d00260334008863f10aa00ac1224029909e00540264017801200544308013002e22d4010c0971176033403f80ad015d005e00a80cd109e00244308013015202b404185fd015d0056427800b1196004c00488a900620144066801500ea00d419a8097003a22d41b88083199d00564278893002a22d401f80a100790056427805110ea1d7446885f70012033400588cb002622a41ae80951176108c23e813302b6015437382450de200dc2324013909e0024454847b091e126424a80cd117622d4038815b0dd6132426684cf0026185400b88cb001e157c2748245008e0f9401083bf11a20d8c2fd87270df60d3c00a4017909e224c01488d1002e00f2009c84f091e22ec24a88b50846126423d80091152235400588cb09ca018446885fb006602a4430400b80f6224a004c89300f6002443088cb00160332004c84f0ec2224c00480b31126159c01e4009909e026445a80cd00a200c425c80830a5200d419a848f003a0c84004805d0ace0fc40098cb280bb213c028801d006200d4247833500ba01e204cc84f0062025c0e9803480f3213c29480cd01060c84628809d021e206a02ec84f056238e410985ca809f0d04468401f909e0a841ed80ab116a0d74027870900b9002e427807910361d84005855b0df202640cd8487003d002e05588b5000600ec041800a80f3213c05588b50222000c43f8e370d5e02e4283803b010606cc2208079084602c424788ba8173213c3b08893093202c430c80b3809600f2058c84f00ce1ae4427887f05260a84001889302720a8c35586b31176037c3848874815f22ec00181a910ea0c043c840ad909e17fc05488b501570a8405340a9909e013c69e400b801621fa053c04d109d02864278497068212dc0508189109101ee007803c804f213c247807b004e137a014c0610051015e02b814080b30164106408b8116330c0468cc0814b0074028c73d109d00c6427854900a200742948051066a00c204ac6b9109d01f668b884e80db2324427405b898201b2010c07d00b60082045c0950116024c5e44095812a2f2a04fc1e10571026e5d08c690116317204bc48b109d0046088801080b30ba40498318802301643568010812b0244664402187660082049c397004102461cc8020811f0e74010408d875e0082045c39f004102261cd8020810b0e44010408389060082040c38f004101fe23f802080fb0df4010402789a2009a03dc4af004d01e630b80268083182c0204077846a008202ec8b510ea0174430407586b20082039c0ff004100de261803680c314c4010402f897618542ae806102d6124c1d8813d032a10ac1458429005e178409f836280e30d5c010406d8ace018202ec2a1045a206c0e784250846009c08188ba809f1264121849500ba033400184990042013c149887e80bb008402e835713ce003c4f2405983be0aa201cc0390edd00361b88059003612e42b781a4800f001c0064045800e011200ac007002901ae00386c080d3001c0554067800e1f22032c0070c5d0186003862a80bf0b341a1405d8456008202dc533004100160288004808f105c010403b86b60082015c5690b7e0a0c0e14027918618e44434007800e17a4471400781022ccc0038b0f165616cc12281c5000f001c0458019011e00ac29d8846800f06ec00385e901de17ac2f7803b004e214a01dc0ef0076009e013828d004e17342e485e90bde034c1328047060e016a01dc5ef0bd607bc01d4007836e001a02dc5cd0b9217442f4861f04ce113c13482e3012e02ec5a24055819634e2018c0310041004e46b801310a90146028873d0361014629480ff00a20bfc42740518c8a04d40eb402380460702027c4830be90136464802d0165012e24c8065006d003609286b503da0eac00687c88093075c010402585fe1a3c012404381d604ea020c2ff0d1e123c00240398072043c088880e807f047c0ac403d8c7e091201bc0370a69009635c8004802f163c2778584802709e4449400f802615942f5802509ba16fc364800f1a7e08ec3158d73002e010a007c565004a1b242df84dd002634fc11d800d001d009600985650bd6009426c80650b7e16e40488079015e08ec42340258aca00dc2dc40138aca16e42b2837b08a21c5c2ed8269002617ac11480a48027004c243802509d20862012c11900270dec00b84e90aca113c29c843d0b22) (ReplayFast.packedGroup 4 0x2601080011116002c1248009001e085a005c0070016220c31c800b000e22d2005c011019a002c01780610076020c11f401180422162006c0290779001e00684b70026001c1e0400d8bae01b2001c02b005e000c0d785d9003d000e00183bc800f001c25b84190bae0072003ce39000d000e0198002801700b400140078e1e36bc0314001800600540178529004a00c4053803700be01cc02c806506e2006400581bd037e003401e8003006e0054017852900e60094053800b001a01640188069000600540178529006e009400880a700e60164018805f00d6019402983710016003401c80230036115c0038077000100e61438d3f07e239ca005c003002a00bc0128011014e14a403980070072002c01f8093011a2e7a01fcba50122318201ec129010d003610d837100ce028c006806e80031e6c0008798806f003c124400380fa00a4294800300fa00a402440078ca202d40038056806b220c01d807113390096012884e8067010442740318efe213a017c68f109d00ae346884e805312644274023891e213a00ecd3d109d00562fd884e80170024427800b0542007409b8014804318e4004401d98d2317404d8089010a319c1988c56802f014419a400b802e0074005401f9a3e03ac7278022803b03340288335003a007c6418051016e)) (q (ReplayFast.packedGroup 2 0x240008029000600bc00285bf0bb2001a002c6290626010c0024007800a36d404f4005801a00060108249019a002400b85290002004c109800f000a0c4c02d8011000e2224445806119a100160058083002600240028051102a219443b8163004d004e0528008800f001c01a4011800e0dc2005c0071105) (ReplayFast.packedGroup 0 0x492))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28198 : (runProg 6 (evenMask 217) (s28198,get4 s28198 0) p28198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h93 h96 h99 h104 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s28198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4848 u76 76) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5831 u127 127),Z958,Z958⟩,⟨(R u7 Z1987 7),Z6884,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5115 u20 20) u84 84) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1212,Z6172,Z1212,Z1212⟩,⟨Z2256,(R Z7258 u99 99),Z2256,Z2256⟩,Z3441⟩,⟨⟨(R u65 Z427 65),Z5371,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6468 u99 99),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2605,Z3780⟩,⟨⟨Z652,(R Z5578 u93 93),Z652,Z652⟩,⟨Z1787,Z6708,Z1787,Z1787⟩,Z2837,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4952 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u93 93),Z5968,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2056 u48 48),Z6903,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u126 Z3205 126)⟩,⟨⟨Z287,(R (R (R Z5137 u20 20) u84 84) u127 127),Z287,Z287⟩,⟨Z1288,Z6244,Z1288,Z1288⟩,⟨Z2310,Z7538,Z2310,Z2310⟩,Z3521⟩,⟨⟨Z486,(R Z5431 u96 96),Z486,Z486⟩,⟨Z1564,Z6536,Z1564,Z1564⟩,(R (R Z2660 u99 99) u116 116),Z3858⟩,⟨⟨(R u7 Z720 7),(R (R Z5616 u96 96) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z6743 u104 104),Z1829,Z1829⟩,(R Z2875 u127 127),Z4610⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5050 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,(R Z6022 u116 116),Z1123,Z1123⟩,⟨(R Z2160 u58 58),Z7083,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3317⟩,⟨⟨(R u71 Z322 71),(R (R Z5169 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1347,Z6356,Z1347,Z1347⟩,⟨(R u126 Z2394 126),(R (R Z7749 u99 99) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R Z541 u76 76),Z5497,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u64 Z1615 64),Z6592,(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2719,(R Z4030 u76 76)⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z5671 u127 127),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1876,(R Z6827 u116 116),Z1876,Z1876⟩,(R u57 Z2945 57),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6084 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R (R Z7156 u99 99) u116 116),Z2207,Z2207⟩,Z3378⟩,⟨⟨(R u7 Z341 7),(R Z5231 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,Z6408,Z1387,Z1387⟩,⟨Z2507,(R (R Z7798 u99 99) u104 104),Z2507,Z2507⟩,Z3690⟩,⟨⟨Z606,(R Z5524 u93 93),Z606,Z606⟩,⟨Z1735,(R Z6644 u99 99),Z1735,Z1735⟩,(R u126 Z2806 126),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z885 u20 20),Z5730,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z6860,Z1931,Z1931⟩,(R u121 Z2961 121),(R (R Z4799 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4879 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z5863,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1231 u84 84),Z6192,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2270,(R Z7265 u99 99),Z2270,Z2270⟩,Z3447⟩,⟨⟨Z436,(R Z5414 u127 127),Z436,Z436⟩,⟨Z1458,Z6484,Z1458,Z1458⟩,Z2611,Z3795⟩,⟨⟨(R u80 Z679 80),(R (R Z5585 u93 93) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1791,Z6719,Z1791,Z1791⟩,Z2849,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4978 u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5988,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6911,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z296,(R (R (R Z5147 u20 20) u84 84) u127 127),Z296,Z296⟩,⟨(R (R Z1314 u30 30) u58 58),Z6256,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2344,(R (R Z7613 u99 99) u104 104),Z2344,Z2344⟩,Z3551⟩,⟨⟨Z491,(R Z5435 u96 96),Z491,Z491⟩,⟨Z1571,Z6548,Z1571,Z1571⟩,(R (R Z2664 u99 99) u116 116),Z3875⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5631 u96 96) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1834,(R Z6757 u99 99),Z1834,Z1834⟩,Z2884,Z4640⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z6032,Z1127,Z1127⟩,⟨Z2166,Z7129,Z2166,Z2166⟩,Z3324⟩,⟨⟨(R u71 Z327 71),(R (R Z5181 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,Z6368,Z1361,Z1361⟩,⟨Z2417,(R (R Z7761 u104 104) u116 116),Z2417,Z2417⟩,Z3645⟩,⟨⟨Z548,(R Z5507 u127 127),Z548,Z548⟩,⟨(R u1 Z1674 1),(R Z6602 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2744 u54 54) u61 61),Z4060⟩,⟨⟨(R u1 Z823 1),(R Z5697 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z6843 u104 104),Z1895,Z1895⟩,(R u121 Z2949 121),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5091 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z6104,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,(R (R Z7165 u104 104) u116 116),Z2222,Z2222⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R Z5246 u96 96) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z6424 u99 99),Z1393,Z1393⟩,⟨(R u121 Z2538 121),(R Z7808 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨Z620,(R Z5537 u93 93),Z620,Z620⟩,⟨Z1749,(R Z6656 u104 104),Z1749,Z1749⟩,(R u126 Z2813 126),Z4294⟩,⟨⟨Z909,Z5759,Z909,Z909⟩,⟨Z1957,(R Z6865 u99 99),Z1957,Z1957⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4812 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4906 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R Z5868 u127 127),Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z6893,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6208 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2276,(R Z7270 u116 116),Z2276,Z2276⟩,Z3488⟩,⟨⟨Z456,(R Z5421 u93 93),Z456,Z456⟩,⟨(R u126 Z1544 126),Z6500,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2620,Z3824⟩,⟨⟨Z687,(R Z5589 u96 96),Z687,Z687⟩,⟨Z1821,Z6725,Z1821,Z1821⟩,Z2854,Z4518⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z5998,Z1104,Z1104⟩,⟨(R u121 Z2121 121),Z6995,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z5154 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1326,Z6272,Z1326,Z1326⟩,⟨(R u126 Z2380 126),Z7659,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨Z500,(R Z5441 u96 96),Z500,Z500⟩,⟨Z1579,Z6560,Z1579,Z1579⟩,Z2669,(R Z3988 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5646 u96 96) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,Z6776,Z1838,Z1838⟩,(R u64 Z2895 64),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5069 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z6052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z7141,Z2185,Z2185⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z6378,Z1372,Z1372⟩,⟨(R u112 Z2428 112),(R Z7774 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3656⟩,⟨⟨Z555,(R (R Z5512 u93 93) u96 96),Z555,Z555⟩,⟨(R u65 Z1695 65),Z6616,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2761,Z4102⟩,⟨⟨(R u65 Z847 65),Z5702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R Z6851 u104 104),Z1919,Z1919⟩,(R u121 Z2953 121),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5097 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),Z6128,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u99 99),Z7204,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3412⟩,⟨⟨Z387,(R Z5311 u127 127),Z387,Z387⟩,⟨Z1398,Z6440,Z1398,Z1398⟩,⟨(R u121 Z2547 121),(R (R Z7824 u99 99) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩,⟨⟨Z625,(R Z5551 u93 93),Z625,Z625⟩,⟨Z1759,(R Z6676 u104 104),Z1759,Z1759⟩,Z2821,(R Z4382 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5784,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1973 u104 104),(R Z6869 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3018,(R (R Z4826 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4911 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R Z5872 u127 127),Z1049,Z1049⟩,⟨(R Z2052 u48 48),Z6897,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 Z3197 126)⟩,⟨⟨Z269,(R (R Z5129 u20 20) u84 84),Z269,Z269⟩,⟨(R u121 Z1270 121),(R Z6228 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2285 112),(R Z7278 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3503⟩,⟨⟨Z472,(R Z5426 u93 93),Z472,Z472⟩,⟨Z1553,Z6524,Z1553,Z1553⟩,Z2632,Z3835⟩,⟨⟨Z703,(R Z5596 u96 96),Z703,Z703⟩,⟨Z1825,Z6738,Z1825,Z1825⟩,Z2863,Z4570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5034,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6010 u104 104),Z1110,Z1110⟩,⟨Z2136,(R Z7036 u116 116),Z2136,Z2136⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z5163 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1339,(R Z6288 u116 116),Z1339,Z1339⟩,⟨(R u126 (R u112 Z2388 112) 126),(R (R Z7716 u99 99) u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3610⟩,⟨⟨Z517,(R Z5472 u127 127),Z517,Z517⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6576 u99 99),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2680,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5652 u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6813 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z6068,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7148,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,Z6390,Z1381,Z1381⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z7787 u104 104),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3666⟩,⟨⟨Z566,(R (R Z5517 u93 93) u96 96),Z566,Z566⟩,⟨Z1724,(R Z6632 u99 99),Z1724,Z1724⟩,Z2770,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5707 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R Z6856 u99 99),Z1923,Z1923⟩,(R u121 Z2957 121),(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1197,Z6148,Z1197,Z1197⟩,⟨(R Z2241 u99 99),Z7248,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3425⟩,⟨⟨(R u65 Z415 65),(R (R Z5351 u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1410,Z6454,Z1410,Z1410⟩,⟨Z2576,(R (R Z7844 u104 104) u116 116),Z2576,Z2576⟩,Z3755⟩,⟨⟨Z647,(R Z5563 u93 93),Z647,Z647⟩,⟨Z1763,(R Z6688 u104 104),Z1763,Z1763⟩,Z2828,(R Z4408 u93 93)⟩,⟨⟨(R Z938 u20 20),(R Z5810 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R (R Z6876 u104 104) u116 116),Z1977,Z1977⟩,(R u57 Z3034 57),(R Z4838 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4853 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5832,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,Z6180,Z1224,Z1224⟩,⟨Z2257,(R Z7260 u104 104),Z2257,Z2257⟩,Z3443⟩,⟨⟨(R u65 Z428 65),Z5380,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6472,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R Z2607 u116 116),Z3782⟩,⟨⟨Z657,(R (R Z5580 u93 93) u127 127),Z657,Z657⟩,⟨Z1788,(R Z6712 u116 116),Z1788,Z1788⟩,Z2839,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4953 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u93 93),Z5976,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z6905,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3206 126)⟩,⟨⟨Z293,(R (R Z5138 u20 20) u84 84),Z293,Z293⟩,⟨(R (R Z1310 u30 30) u58 58),Z6248,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2336,(R Z7590 u99 99),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R Z488 u76 76),(R Z5432 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,Z6538,Z1566,Z1566⟩,(R Z2661 u116 116),Z3861⟩,⟨⟨(R u7 Z722 7),(R (R Z5624 u96 96) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z6744,Z1830,Z1830⟩,(R Z2876 u127 127),Z4614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5053 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R Z6024 u116 116),Z1124,Z1124⟩,⟨(R (R Z2161 u46 46) u58 58),Z7084,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1349,Z6360,Z1349,Z1349⟩,⟨Z2401,(R (R Z7752 u99 99) u116 116),Z2401,Z2401⟩,Z3633⟩,⟨⟨(R Z543 u76 76),(R Z5498 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R Z6596 u116 116),Z1659,Z1659⟩,Z2735,(R Z4038 u76 76)⟩,⟨⟨Z811,Z5685,Z811,Z811⟩,⟨Z1879,(R Z6832 u99 99),Z1879,Z1879⟩,(R u57 Z2946 57),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z6088,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z7157 u99 99),Z2210,Z2210⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R (R Z5234 u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z6410,Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z7799 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨Z609,(R Z5527 u93 93),Z609,Z609⟩,⟨Z1739,(R (R Z6646 u99 99) u116 116),Z1739,Z1739⟩,(R u126 Z2807 126),Z4276⟩,⟨⟨Z895,Z5741,Z895,Z895⟩,⟨Z1937,(R Z6861 u116 116),Z1937,Z1937⟩,(R u121 Z2962 121),(R (R Z4800 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4881 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z5864,Z969,Z969⟩,⟨(R u7 Z1996 7),Z6890,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3107⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u96 96),Z6194,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2271,Z7266,Z2271,Z2271⟩,Z3449⟩,⟨⟨Z440,(R (R Z5418 u93 93) u96 96),Z440,Z440⟩,⟨Z1459,(R Z6488 u116 116),Z1459,Z1459⟩,(R Z2612 u116 116),Z3799⟩,⟨⟨(R u80 Z680 80),(R (R Z5586 u93 93) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,Z2850,Z4478⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4979 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5990,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6912 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z297,(R (R Z5148 u20 20) u84 84),Z297,Z297⟩,⟨Z1316,Z6260,Z1316,Z1316⟩,⟨Z2345,(R (R Z7616 u99 99) u116 116),Z2345,Z2345⟩,Z3563⟩,⟨⟨(R Z492 u76 76),(R Z5437 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1574,(R Z6550 u104 104),Z1574,Z1574⟩,(R Z2665 u99 99),Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5642 u96 96) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1835,(R Z6759 u104 104),Z1835,Z1835⟩,(R u64 Z2886 64),(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5061 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z6036,Z1128,Z1128⟩,⟨Z2173,(R Z7130 u99 99),Z2173,Z2173⟩,Z3326⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1364,Z6372,Z1364,Z1364⟩,⟨(R Z2423 u48 48),(R Z7769 u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3647⟩,⟨⟨Z549,(R Z5508 u127 127),Z549,Z549⟩,⟨(R u1 Z1675 1),(R Z6604 u99 99),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2755,Z4082⟩,⟨⟨(R u65 Z840 65),Z5698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z6846 u116 116),Z1897,Z1897⟩,(R u121 Z2950 121),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5092 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),Z6114,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,Z7179,Z2228,Z2228⟩,Z3386⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5257 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1394,Z6428,Z1394,Z1394⟩,⟨(R u121 Z2541 121),(R Z7809 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩,⟨⟨Z621,(R Z5538 u93 93),Z621,Z621⟩,⟨Z1750,Z6664,Z1750,Z1750⟩,(R u126 Z2815 126),(R Z4310 u127 127)⟩,⟨⟨Z910,Z5766,Z910,Z910⟩,⟨Z1969,(R Z6866 u99 99),Z1969,Z1969⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,Z5869,Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6894 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z247,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z247,Z247⟩,⟨(R u57 Z1242 57),Z6212,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2279 112),(R (R Z7273 u99 99) u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3498⟩,⟨⟨Z459,(R Z5422 u93 93),Z459,Z459⟩,⟨(R u126 Z1545 126),(R Z6508 u99 99),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2623,Z3825⟩,⟨⟨(R u80 Z689 80),(R Z5590 u96 96),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1822,(R Z6726 u104 104),Z1822,Z1822⟩,Z2855,Z4524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z6002 u99 99),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z6996 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3231⟩,⟨⟨(R u7 Z315 7),(R (R Z5155 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1328,(R Z6276 u104 104),Z1328,Z1328⟩,⟨(R u126 Z2382 126),Z7701,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨Z503,(R Z5453 u127 127),Z503,Z503⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6562 u116 116),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2672,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5647 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1839,Z6794,Z1839,Z1839⟩,Z2897,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5071 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z6056,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z7145 u99 99),Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u71 Z332 71),(R (R Z5187 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z6380,Z1373,Z1373⟩,⟨(R u112 Z2429 112),(R (R Z7777 u99 99) u104 104),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3661⟩,⟨⟨Z560,(R (R Z5513 u93 93) u96 96),Z560,Z560⟩,⟨(R u65 Z1704 65),Z6620,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2764,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,Z6852,Z1920,Z1920⟩,(R u121 Z2954 121),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5100 u20 20) u84 84),Z163,Z163⟩,⟨(R u71 Z1174 71),Z6130,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,(R Z7220 u99 99),Z2238,Z2238⟩,Z3413⟩,⟨⟨(R u1 Z389 1),Z5315,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1400,(R Z6444 u116 116),Z1400,Z1400⟩,⟨(R u121 Z2548 121),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨Z626,(R (R Z5558 u93 93) u127 127),Z626,Z626⟩,⟨Z1760,(R Z6680 u104 104),Z1760,Z1760⟩,Z2825,(R Z4386 u93 93)⟩,⟨⟨(R Z914 u84 84),Z5792,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1974 u104 104),(R Z6872 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3030 57),(R (R Z4827 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),Z5956,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2053,Z6898,Z2053,Z2053⟩,(R u126 Z3198 126)⟩,⟨⟨Z270,(R (R Z5132 u20 20) u84 84),Z270,Z270⟩,⟨(R u121 Z1271 121),Z6232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2292 u76 76),(R (R Z7285 u104 104) u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3505⟩,⟨⟨Z476,(R Z5427 u93 93),Z476,Z476⟩,⟨Z1554,(R Z6528 u116 116),Z1554,Z1554⟩,Z2635,Z3839⟩,⟨⟨Z705,(R (R Z5597 u96 96) u127 127),Z705,Z705⟩,⟨Z1826,Z6739,Z1826,Z1826⟩,Z2864,Z4590⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5045,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R Z6012 u104 104),Z1113,Z1113⟩,⟨Z2151,Z7044,Z2151,Z2151⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1340,Z6292,Z1340,Z1340⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7734 u99 99),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3611⟩,⟨⟨Z518,Z5473,Z518,Z518⟩,⟨(R (R Z1604 u96 96) u127 127),Z6580,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2683,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5661,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6816 u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R (R Z2928 u104 104) u128 128),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5076 u20 20) u84 84),Z88,Z88⟩,⟨(R u7 Z1145 7),Z6072,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z7150 u116 116),Z2198,Z2198⟩,Z3372⟩,⟨⟨(R u7 Z337 7),(R Z5221 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z6392,Z1384,Z1384⟩,⟨(R u112 (R u80 Z2487 80) 112),(R (R Z7789 u104 104) u116 116),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3670⟩,⟨⟨Z599,(R (R Z5519 u93 93) u96 96),Z599,Z599⟩,⟨Z1726,(R (R Z6634 u99 99) u104 104),Z1726,Z1726⟩,Z2771,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5711,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6857,Z1924,Z1924⟩,(R u121 Z2958 121),(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1203 u20 20),(R Z6152 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,(R Z7252 u104 104),Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u65 Z418 65),Z5352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1413,Z6456,Z1413,Z1413⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7846 u104 104) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z649 u93 93),(R (R Z5565 u93 93) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1764,Z6692,Z1764,Z1764⟩,Z2830,(R Z4409 u93 93)⟩,⟨⟨(R Z940 u20 20),Z5826,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6879 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R Z4841 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4857 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5834 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6184,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2258,Z7261,Z2258,Z2258⟩,Z3445⟩,⟨⟨(R u65 Z430 65),Z5395,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6476 u104 104),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2608 u116 116),Z3783⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5581 u93 93),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1789,Z6713,Z1789,Z1789⟩,Z2842,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4965 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5980,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6906,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z294,(R (R Z5140 u20 20) u84 84),Z294,Z294⟩,⟨(R (R Z1311 u30 30) u58 58),Z6252,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2339,(R Z7598 u99 99),Z2339,Z2339⟩,Z3545⟩,⟨⟨(R Z489 u76 76),(R Z5433 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1568,(R Z6542 u99 99),Z1568,Z1568⟩,(R (R Z2662 u99 99) u116 116),Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5627 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z6746 u116 116),Z1831,Z1831⟩,(R Z2877 u127 127),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5055 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z6028,Z1125,Z1125⟩,⟨(R (R Z2162 u46 46) u58 58),Z7107,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u71 Z325 71),(R (R Z5178 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,Z6362,Z1355,Z1355⟩,⟨Z2413,(R Z7754 u104 104),Z2413,Z2413⟩,Z3642⟩,⟨⟨(R Z544 u76 76),(R Z5502 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),Z6598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2738,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5686 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z6839,Z1888,Z1888⟩,(R u57 Z2947 57),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z6092,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z7158 u104 104),Z2212,Z2212⟩,Z3382⟩,⟨⟨(R u71 Z361 71),(R Z5235 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z6416,Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z7800 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨Z615,(R (R Z5531 u93 93) u127 127),Z615,Z615⟩,⟨Z1744,(R (R Z6648 u99 99) u116 116),Z1744,Z1744⟩,(R u126 Z2809 126),Z4278⟩,⟨⟨Z899,(R Z5742 u127 127),Z899,Z899⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6863 u99 99),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2963 121),(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4902 u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5866,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6891,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6200,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u112 Z2273 112),(R Z7267 u104 104),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3456⟩,⟨⟨Z452,(R Z5419 u93 93),Z452,Z452⟩,⟨Z1461,Z6492,Z1461,Z1461⟩,Z2613,Z3806⟩,⟨⟨(R u80 Z681 80),(R Z5587 u96 96),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1819,Z6723,Z1819,Z1819⟩,Z2851,Z4482⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4990 u96 96) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5992,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6991,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3219 64)⟩,⟨⟨Z298,(R (R Z5151 u20 20) u84 84),Z298,Z298⟩,⟨Z1317,Z6264,Z1317,Z1317⟩,⟨Z2346,(R Z7617 u99 99),Z2346,Z2346⟩,Z3568⟩,⟨⟨Z493,(R Z5438 u96 96),Z493,Z493⟩,⟨Z1577,Z6554,Z1577,Z1577⟩,Z2667,(R Z3895 u76 76)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5643 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1836,(R Z6762 u116 116),Z1836,Z1836⟩,(R u64 Z2887 64),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5065 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z6040,Z1129,Z1129⟩,⟨Z2177,(R Z7132 u104 104),Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u71 Z329 71),(R (R Z5183 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R Z6374 u99 99),Z1369,Z1369⟩,⟨(R Z2425 u48 48),(R Z7771 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3649⟩,⟨⟨Z550,(R (R Z5509 u93 93) u96 96),Z550,Z550⟩,⟨(R u65 Z1692 65),(R Z6610 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2757,Z4084⟩,⟨⟨(R u65 Z843 65),Z5699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,Z6848,Z1905,Z1905⟩,(R u121 Z2951 121),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z5093 u20 20) u84 84),Z156,Z156⟩,⟨(R u71 Z1169 71),Z6120,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,Z7185,Z2234,Z2234⟩,Z3388⟩,⟨⟨(R u71 Z366 71),Z5260,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1395,(R Z6432 u104 104),Z1395,Z1395⟩,⟨(R u121 Z2542 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨Z623,(R (R Z5541 u93 93) u127 127),Z623,Z623⟩,⟨Z1757,(R Z6668 u116 116),Z1757,Z1757⟩,(R u126 Z2816 126),(R Z4318 u96 96)⟩,⟨⟨(R Z911 u84 84),Z5777,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z6867 u99 99) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4818 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5870 u127 127),Z1046,Z1046⟩,⟨(R (R Z2024 u99 99) u104 104),Z6895,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z267,(R (R Z5127 u20 20) u84 84),Z267,Z267⟩,⟨(R u57 Z1248 57),(R Z6216 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2280 112),(R (R Z7276 u99 99) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3500⟩,⟨⟨Z461,(R Z5423 u93 93),Z461,Z461⟩,⟨(R u126 Z1546 126),Z6512,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2625,Z3830⟩,⟨⟨(R u80 Z690 80),(R Z5592 u96 96),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1823,(R Z6729 u116 116),Z1823,Z1823⟩,Z2857,Z4554⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5019,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,(R Z6004 u99 99),Z1106,Z1106⟩,⟨(R u121 Z2128 121),Z7001,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1336,Z6280,Z1336,Z1336⟩,⟨(R u126 Z2384 126),Z7704,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3585⟩,⟨⟨Z514,(R Z5463 u127 127),Z514,Z514⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6568,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,Z2677,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R Z5649 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,Z6795,Z1859,Z1859⟩,(R u64 Z2898 64),(R Z4725 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z6060,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z7146,Z2187,Z2187⟩,Z3355⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,(R Z6382 u104 104),Z1375,Z1375⟩,⟨(R Z2453 u127 127),(R (R Z7780 u99 99) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3663⟩,⟨⟨Z561,(R (R Z5515 u93 93) u96 96),Z561,Z561⟩,⟨Z1712,(R Z6622 u116 116),Z1712,Z1712⟩,Z2766,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u65 Z851 65),(R Z5704 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1921,(R Z6854 u116 116),Z1921,Z1921⟩,(R u121 Z2955 121),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z6136,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u99 99),Z7227,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R Z5341 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1406,Z6448,Z1406,Z1406⟩,⟨Z2556,(R (R Z7828 u99 99) u116 116),Z2556,Z2556⟩,Z3752⟩,⟨⟨Z629,(R Z5561 u93 93),Z629,Z629⟩,⟨Z1761,(R (R Z6682 u104 104) u116 116),Z1761,Z1761⟩,Z2826,(R Z4392 u93 93)⟩,⟨⟨(R Z916 u84 84),Z5794,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1975,(R Z6874 u104 104),Z1975,Z1975⟩,(R u57 Z3032 57),(R (R Z4835 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4926,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,Z5960,Z1072,Z1072⟩,⟨(R Z2054 u48 48),(R Z6899 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u126 Z3199 126)⟩,⟨⟨Z271,(R (R Z5133 u20 20) u84 84),Z271,Z271⟩,⟨(R u121 Z1276 121),Z6238,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z7367,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z483,(R Z5429 u93 93),Z483,Z483⟩,⟨Z1557,Z6532,Z1557,Z1557⟩,Z2652,Z3840⟩,⟨⟨(R u7 Z716 7),(R Z5602 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z6740,Z1827,Z1827⟩,(R Z2872 u127 127),Z4602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5047,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6016,Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7046 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z5167 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z7742,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨Z519,(R Z5480 u127 127),Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6584 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2689 u20 20),(R Z4012 u76 76)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z5662 u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6818,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5078 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6076 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,(R (R Z7153 u99 99) u104 104),Z2200,Z2200⟩,Z3373⟩,⟨⟨(R u7 Z338 7),(R Z5224 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,Z6400,Z1385,Z1385⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z7790 u104 104),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3675⟩,⟨⟨Z602,(R (R (R Z5520 u93 93) u96 96) u127 127),Z602,Z602⟩,⟨Z1729,(R (R Z6636 u99 99) u104 104),Z1729,Z1729⟩,(R u126 Z2800 126),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z864,Z5715,Z864,Z864⟩,⟨Z1925,(R Z6858 u104 104),Z1925,Z1925⟩,(R u121 Z2959 121),(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5111 u20 20) u84 84) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1205 u20 20),Z6160,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2246,Z7253,Z2246,Z2246⟩,Z3428⟩,⟨⟨(R u65 Z422 65),Z5361,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u20 20),Z6460,(R Z1419 u20 20),(R Z1419 u20 20)⟩,(R (R Z2585 u54 54) u58 58),Z3757⟩,⟨⟨(R Z650 u93 93),(R (R Z5576 u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1773,Z6700,Z1773,Z1773⟩,Z2834,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R Z942 u20 20),Z5828,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6881 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3047 121),(R Z4846 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4866 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z5836 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3091⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6188,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u112 Z2269 112),Z7262,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3446⟩,⟨⟨(R u65 Z431 65),Z5410,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6480,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R Z2610 u116 116),Z3786⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5583 u93 93) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1790,Z6717,Z1790,Z1790⟩,Z2848,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4966 u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5984,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6909,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3208 126)⟩,⟨⟨Z295,(R (R Z5142 u20 20) u84 84),Z295,Z295⟩,⟨(R (R Z1313 u30 30) u58 58),Z6254,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2342,Z7604,Z2342,Z2342⟩,Z3550⟩,⟨⟨(R Z490 u76 76),(R Z5434 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1569,(R Z6544 u99 99),Z1569,Z1569⟩,(R (R Z2663 u99 99) u116 116),Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5628 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z6755,Z1833,Z1833⟩,Z2878,Z4630⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,Z6030,Z1126,Z1126⟩,⟨Z2164,Z7128,Z2164,Z2164⟩,Z3322⟩,⟨⟨(R u71 Z326 71),(R (R Z5180 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z6366,Z1358,Z1358⟩,⟨Z2415,(R Z7759 u104 104),Z2415,Z2415⟩,Z3644⟩,⟨⟨Z545,(R Z5505 u127 127),Z545,Z545⟩,⟨(R u1 Z1672 1),Z6600,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z6841 u99 99),Z1893,Z1893⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5090 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z6100,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,(R Z7163 u104 104),Z2213,Z2213⟩,Z3384⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5244 u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1391,Z6420,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R (R Z7801 u99 99) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨Z618,(R Z5534 u93 93),Z618,Z618⟩,⟨Z1746,(R Z6652 u99 99),Z1746,Z1746⟩,(R u126 Z2812 126),Z4282⟩,⟨⟨Z908,(R Z5751 u127 127),Z908,Z908⟩,⟨Z1956,(R (R Z6864 u99 99) u104 104),Z1956,Z1956⟩,(R u121 Z2964 121),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4905 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5867 u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6892,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6204,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u112 Z2274 112),Z7268,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3458⟩,⟨⟨Z453,(R Z5420 u93 93),Z453,Z453⟩,⟨(R (R Z1470 u30 30) u61 61),Z6494,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2619,Z3823⟩,⟨⟨Z683,(R Z5588 u96 96),Z683,Z683⟩,⟨Z1820,(R Z6724 u99 99),Z1820,Z1820⟩,Z2852,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5996,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6993,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z5152 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1325,(R Z6268 u99 99),Z1325,Z1325⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7652,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3569⟩,⟨⟨Z497,(R Z5439 u96 96),Z497,Z497⟩,⟨Z1578,Z6558,Z1578,Z1578⟩,Z2668,(R Z3976 u76 76)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5644 u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1837,(R Z6772 u99 99),Z1837,Z1837⟩,Z2888,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5068 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z6048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z7140 u104 104),Z2183,Z2183⟩,Z3351⟩,⟨⟨(R u71 Z330 71),(R (R Z5184 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z6376 u99 99),Z1370,Z1370⟩,⟨Z2427,Z7772,Z2427,Z2427⟩,Z3651⟩,⟨⟨Z554,(R (R Z5511 u93 93) u96 96),Z554,Z554⟩,⟨(R u65 Z1694 65),(R Z6612 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2758,Z4086⟩,⟨⟨(R u65 Z845 65),(R Z5701 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1918,(R Z6849 u99 99),Z1918,Z1918⟩,(R u121 Z2952 121),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z159,(R (R Z5094 u20 20) u84 84),Z159,Z159⟩,⟨(R u71 Z1171 71),Z6124,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u99 99),Z7203,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3390⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5284 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1397,Z6436,Z1397,Z1397⟩,⟨(R u121 Z2544 121),(R (R Z7823 u99 99) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3715⟩,⟨⟨Z624,(R (R Z5550 u93 93) u127 127),Z624,Z624⟩,⟨Z1758,Z6672,Z1758,Z1758⟩,(R u126 Z2818 126),(R Z4380 u93 93)⟩,⟨⟨(R Z912 u84 84),Z5781,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1972 u104 104),(R Z6868 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4909 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R Z5871 u127 127),Z1047,Z1047⟩,⟨Z2042,(R Z6896 u104 104),Z2042,Z2042⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z268,(R (R Z5128 u20 20) u84 84),Z268,Z268⟩,⟨(R u121 Z1265 121),Z6224,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2282,(R Z7277 u99 99),Z2282,Z2282⟩,Z3501⟩,⟨⟨Z462,(R Z5425 u93 93),Z462,Z462⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z6516 u104 104),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,Z2630,Z3833⟩,⟨⟨(R u80 Z692 80),(R Z5595 u96 96),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1824,Z6731,Z1824,Z1824⟩,Z2858,Z4558⟩⟩,⟨⟨⟨Z35,Z5032,Z35,Z35⟩,⟨Z1108,Z6008,Z1108,Z1108⟩,⟨Z2131,(R Z7030 u104 104),Z2131,Z2131⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5157 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1337,Z6284,Z1337,Z1337⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z7713 u99 99) u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3593⟩,⟨⟨Z515,Z5471,Z515,Z515⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6572,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2678,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5651 u96 96) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z6811 u99 99),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,Z2908,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5073 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z6062,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z7147 u104 104),Z2188,Z2188⟩,Z3357⟩,⟨⟨Z334,(R (R (R Z5191 u20 20) u84 84) u127 127),Z334,Z334⟩,⟨Z1376,(R Z6384 u104 104),Z1376,Z1376⟩,⟨(R u112 Z2481 112),(R Z7781 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3665⟩,⟨⟨Z562,(R (R Z5516 u93 93) u96 96),Z562,Z562⟩,⟨Z1723,Z6628,Z1723,Z1723⟩,Z2767,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5706 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1922,Z6855,Z1922,Z1922⟩,(R u121 Z2956 121),(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z6144 u99 99),Z1182,Z1182⟩,⟨(R Z2240 u99 99),(R Z7246 u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R Z5348 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1407,Z6452,Z1407,Z1407⟩,⟨Z2560,(R (R Z7830 u99 99) u116 116),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R Z646 u93 93),(R Z5562 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1762,(R (R Z6684 u104 104) u116 116),Z1762,Z1762⟩,Z2827,(R Z4402 u93 93)⟩,⟨⟨Z917,(R Z5795 u127 127),Z917,Z917⟩,⟨(R Z1976 u104 104),(R Z6875 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3033 57),(R (R (R Z4837 u76 76) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u93 93),Z5964,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2055 u48 48),Z6900,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u126 Z3204 126)⟩,⟨⟨Z272,(R (R Z5135 u20 20) u84 84),Z272,Z272⟩,⟨(R u121 Z1277 121),Z6240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z7531,Z2308,Z2308⟩,Z3519⟩,⟨⟨Z485,(R (R Z5430 u93 93) u127 127),Z485,Z485⟩,⟨Z1560,Z6534,Z1560,Z1560⟩,Z2657,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5606 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6741 u99 99),Z1828,Z1828⟩,(R Z2873 u127 127),Z4603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5048,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z6020,Z1116,Z1116⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7048 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z5168 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1346,Z6354,Z1346,Z1346⟩,⟨(R u126 Z2393 126),(R Z7743 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R Z5487 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1611,Z6588,Z1611,Z1611⟩,(R Z2691 u20 20),(R Z4014 u76 76)⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z5670,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1871,(R Z6822 u99 99),Z1871,Z1871⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5086 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6080,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2206,(R Z7154 u99 99),Z2206,Z2206⟩,Z3375⟩,⟨⟨(R u7 Z340 7),(R Z5227 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z6404,Z1386,Z1386⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7796 u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3689⟩,⟨⟨Z603,(R Z5523 u93 93),Z603,Z603⟩,⟨Z1734,(R Z6640 u99 99),Z1734,Z1734⟩,(R u126 Z2803 126),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z882,(R Z5716 u127 127),Z882,Z882⟩,⟨Z1928,Z6859,Z1928,Z1928⟩,(R u121 Z2960 121),(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1207 u20 20),Z6168,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2251,Z7257,Z2251,Z2251⟩,Z3430⟩,⟨⟨(R u65 Z424 65),Z5367,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1424,Z6464,Z1424,Z1424⟩,Z2596,Z3763⟩,⟨⟨(R Z651 u93 93),(R Z5577 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1779,(R Z6704 u116 116),Z1779,Z1779⟩,Z2836,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z943,Z5829,Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6883 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),(R Z4847 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28198 ok28198)
