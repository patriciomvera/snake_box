import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s19763 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135012667535654928) (lf 90119) (lf 90119)) (node (lf 1089973376418857106) (lf 1044940129259290680) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990819) (lf 1098976173398622258) (lf 1990819) (lf 1990819)) (lf 3391797)) (node (node (lf 1140973579) (lf 783712102304301084) (lf 1140973579) (lf 1140973579)) (node (lf 32439015923739) (lf 9002758780282980319240) (lf 32439015923739) (lf 32439015923739)) (lf 62129856946281) (lf 3309933)) (node (node (lf 3959644171) (lf 9298122885732774887482) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 828739303156154380) (lf 1630403) (lf 1630403)) (lf 1153058410315284664) (lf 117658683621400)) (node (node (lf 1466531) (lf 1004403881369075724) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 6936804525309719674918) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445859000902036996286) (lf 1116998268757762112))) (node (node (node (lf 1597587) (lf 981870486713761816) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 14965997636) (lf 1499191) (lf 1499191)) (node (lf 15638257831) (lf 1044936275599589432) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 1543675923) (lf 8043744272225569259548) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 7453313342881852227592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443662515) (lf 3449251)) (node (node (lf 86322065875085) (lf 9150566950839874437184) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 747678908178284564) (lf 1630345) (lf 1630345)) (lf 16846250203) (lf 878307490923020316)) (node (node (lf 7046897703) (lf 1062972117538930708) (lf 7046897703) (lf 7046897703)) (node (lf 50033349713947) (lf 9002857875967457067046) (lf 50033349713947) (lf 50033349713947)) (lf 3162371) (lf 1135024766928781398))) (node (node (node (lf 11208351879) (lf 1116992771199516696) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 1062972121699680338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8255283307) (lf 891816085010546748) (lf 8255283307) (lf 8255283307)) (lf 3260747)) (node (node (lf 15944596496403) (lf 95665028448302) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685107357) (lf 1044909887320522760) (lf 12685107357) (lf 12685107357)) (lf 1135043461982863588) (lf 3506559)) (node (node (lf 221207) (lf 1135024762163822678) (lf 221207) (lf 221207)) (node (lf 1941645) (lf 828743699860488212) (lf 1941645) (lf 1941645)) (lf 139105067245757) (lf 1116988376039227438)) (node (node (lf 1548459) (lf 1099000915765919782) (lf 1548459) (lf 1548459)) (node (lf 1567320846287716380) (lf 828755794488393770) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3440913) (lf 5234688016))) (node (node (node (lf 11476885643) (lf 136347495546904) (lf 11476885643) (lf 11476885643)) (node (lf 466969) (lf 6124985639985762959368) (lf 466969) (lf 466969)) (node (lf 200118633341034) (lf 1099005860212703300) (lf 200118633341034) (lf 200118633341034)) (lf 3490139)) (node (node (lf 48929945346069) (lf 864791190456238134) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 6936723446222775697420) (lf 1581121) (lf 1581121)) (lf 66528440295513) (lf 13087014928)) (node (node (lf 8191210140627507527822) (lf 1004396184519131144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443400341) (lf 8560199058696801173524) (lf 16443400341) (lf 16443400341)) (lf 974959) (lf 102265520914490)) (node (node (lf 16040452263) (lf 1004413779524010034) (lf 16040452263) (lf 16040452263)) (node (lf 942183) (lf 9002839868166017318962) (lf 942183) (lf 942183)) (lf 3408159) (lf 963865983540641808)))) (node (node (node (node (lf 1106053) (lf 1117010363385823248) (lf 1106053) (lf 1106053)) (node (lf 499763) (lf 1004411581171810364) (lf 499763) (lf 499763)) (node (lf 16443613413) (lf 846777889579302968) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 3154239495) (lf 783712104586002460) (lf 3154239495) (lf 3154239495)) (node (lf 103916399648939) (lf 8560054936911655288840) (lf 103916399648939) (lf 103916399648939)) (lf 1657395039200723052) (lf 3408241)) (node (node (lf 12550643867) (lf 981890277923471424) (lf 12550643867) (lf 12550643867)) (node (lf 21743837250) (lf 9002839847275296391180) (lf 21743837250) (lf 21743837250)) (lf 8389615731) (lf 10939531288)) (node (node (lf 100617059360903) (lf 860278798225293332) (lf 100617059360903) (lf 100617059360903)) (node (lf 53332287348761) (lf 828753597075750950) (lf 53332287348761) (lf 53332287348761)) (lf 8658067553) (lf 117658683621454))) (node (node (node (lf 10000375941) (lf 1134992876326060056) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407757334) (lf 1004413780866187334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 909828285704781880) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 5570453523) (lf 1134992876326617116) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 8560117987306438590472) (lf 68723839311931) (lf 68723839311931)) (lf 16846315699) (lf 3219847)) (node (node (lf 103914654638229) (lf 1135012667535917120) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979639883) (lf 6567806583544469602324) (lf 58829979639883) (lf 58829979639883)) (lf 2072701) (lf 89620667564060)) (node (node (lf 860169) (lf 860288695038050342) (lf 860169) (lf 860169)) (node (lf 120410684874907) (lf 1098969576328691750) (lf 120410684874907) (lf 120410684874907)) (lf 3252619) (lf 10939662432))) (node (node (node (lf 7305658333200028598407) (lf 102262098051096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 466999) (lf 134155384815704) (lf 466999) (lf 466999)) (node (lf 16040960235) (lf 1098981670956597308) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 10537312403) (lf 9150548926545760272430) (lf 10537312403) (lf 10537312403)) (node (lf 16980123837) (lf 74772965425160) (lf 16980123837) (lf 16980123837)) (lf 7986896983) (lf 89620666875920)) (node (node (lf 86441664369572614215221262) (lf 1117012562409160794) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 8560117993903508357140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9445872513900345131196) (lf 864791194952532022)) (node (node (lf 1548429) (lf 122606955561002) (lf 1548429) (lf 1548429)) (node (lf 778331) (lf 8560118005998136262698) (lf 778331) (lf 778331)) (lf 3227925) (lf 7516389392))) (node (node (node (lf 1155085) (lf 117655261069336) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 8559955857719852957704) (lf 8120705081) (lf 8120705081)) (lf 16980484331) (lf 3408225)) (node (node (lf 48932092846101) (lf 100062001217590) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705601568) (lf 6789167508031340363788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 113643749955258445950812216) (lf 138549404860432)) (node (node (lf 4362346525) (lf 122604673859592) (lf 4362346525) (lf 4362346525)) (node (lf 1998996) (lf 6789167522324991524902) (lf 1998996) (lf 1998996)) (lf 2105591) (lf 1116999922454822970)) (node (node (lf 1573038) (lf 1062972119552196658) (lf 1573038) (lf 1573038)) (node (lf 1925349) (lf 8560136024794692288562) (lf 1925349) (lf 1925349)) (lf 3522847) (lf 1116988373152940048)))) (node (node (node (node (lf 1597573) (lf 136347495694352) (lf 1597573) (lf 1597573)) (node (lf 7852154901) (lf 122608163717180) (lf 7852154901) (lf 7852154901)) (node (lf 7047274567) (lf 846777891189915704) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 95667109314694) (lf 9297996768450533867548) (lf 95667109314694) (lf 95667109314694)) (node (lf 102816351084699) (lf 7453286321284087955464) (lf 102816351084699) (lf 102816351084699)) (lf 7986896979) (lf 3506545)) (node (node (lf 15944730714125) (lf 1135012667535769664) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 1098955282677727244) (lf 47834057990151) (lf 47834057990151)) (lf 8255266875) (lf 136352529055768)) (node (node (lf 819750800901554310) (lf 1004403881905946644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1549304248486510616) (lf 846767993974652966) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8658034753) (lf 10939662414))) (node (node (node (lf 2617319431) (lf 95663954444312) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 1004418179181199434) (lf 101717107859607) (lf 101717107859607)) (node (lf 7584161895) (lf 1062950674377670712) (lf 7584161895) (lf 7584161895)) (lf 3227973)) (node (node (lf 14161191059) (lf 819750796135940142) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 7305757404690416893960) (lf 4362575901) (lf 4362575901)) (lf 8389599349) (lf 3441021)) (node (node (lf 720662262378037388) (lf 117654187327566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519691862294538) (lf 8560054943508725055508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727329366109) (lf 837765199141748782)) (node (node (lf 1342130966160039946) (lf 1004411579695415334) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1126021967331868826) (lf 8707908129171172032550) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326211) (lf 138551552344160))) (node (node (node (lf 9195012228) (lf 963875879145439256) (lf 9195012228) (lf 9195012228)) (node (lf 35737953558553) (lf 1062977070374420584) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040943819) (lf 1044938474623008828) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 3691192343) (lf 9150566940944269787182) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 8707908112678497615880) (lf 532543) (lf 532543)) (lf 16712130775) (lf 105564055535632)) (node (node (lf 1826977) (lf 1135043453861691488) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421186) (lf 7305757411287486660628) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1153060609204256956) (lf 100066497790006)) (node (node (lf 129754989936780) (lf 122606955724842) (lf 129754989936780) (lf 129754989936780)) (node (lf 1827031) (lf 8560136020396645777450) (lf 1827031) (lf 1827031)) (lf 3490073) (lf 837755296490422288))) (node (node (node (lf 147336437301261) (lf 1117012562409111576) (lf 147336437301261) (lf 147336437301261)) (node (lf 12886417590) (lf 6567788562548890320904) (lf 12886417590) (lf 12886417590)) (lf 2072813) (lf 3514795)) (node (node (lf 84628054252200188107210772) (lf 1116992771199991862) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17248559293) (lf 801717705391882252) (lf 17248559293) (lf 17248559293)) (lf 136905775554745) (lf 100066497314840)) (node (node (lf 6509830169) (lf 122604674023432) (lf 6509830169) (lf 6509830169)) (node (lf 48934106587159) (lf 6789203551122010554406) (lf 48934106587159) (lf 48934106587159)) (lf 2056439) (lf 963875884313002048)) (node (node (lf 7718002739) (lf 122607895085112) (lf 7718002739) (lf 7718002739)) (node (lf 1925351) (lf 97862709444658) (lf 1925351) (lf 1925351)) (lf 3309867) (lf 864793387331960848)))) (node (node (node (node (lf 1597575) (lf 819740897712504856) (lf 1597575) (lf 1597575)) (node (lf 499733) (lf 122608834625604) (lf 499733) (lf 499733)) (node (lf 6912794663) (lf 909828284765208632) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 1224996691971784716) (lf 864776896805077020) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7010609527555859234970) (lf 9002812823478508863496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 111830139851395719213236274) (lf 3309941)) (node (node (lf 51131384569877) (lf 9150548936441364922432) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503909063) (lf 6789149498030877360148) (lf 15503909063) (lf 15503909063)) (lf 16980599003) (lf 783715955829489692)) (node (node (lf 8486322024707295297670) (lf 1004413777510744084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 67626206978131) (lf 846767995316830246) (lf 67626206978131) (lf 67626206978131)) (lf 17249050873) (lf 981902379597906006))) (node (node (node (lf 9597689991) (lf 864791188308672536) (lf 9597689991) (lf 9597689991)) (node (lf 135801968320663) (lf 1099000918181838922) (lf 135801968320663) (lf 135801968320663)) (node (lf 16712016101) (lf 1098979471933538360) (lf 16712016101) (lf 16712016101)) (lf 3162439)) (node (node (lf 14161240211) (lf 864786791201767470) (lf 14161240211) (lf 14161240211)) (node (lf 11658900736126696767516) (lf 846751502910849032) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 16980549875) (lf 3383707)) (node (node (lf 846764701413179532) (lf 138546787385422) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1053962173196812426) (lf 8560090972305744085012) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 114852675792889672658419772) (lf 95668451147822)) (node (node (lf 11745452171) (lf 122606687322150) (lf 11745452171) (lf 11745452171)) (node (lf 53332555816989) (lf 801734196724121642) (lf 53332555816989) (lf 53332555816989)) (lf 3293453) (lf 95660598820880))) (node (node (node (lf 2885787659) (lf 1116998268757737496) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 6789032397843495747592) (lf 66524279136281) (lf 66524279136281)) (node (lf 15772246187) (lf 8707908141265799938108) (lf 15772246187) (lf 15772246187)) (lf 3277145)) (node (node (lf 14429642899) (lf 1116988373153480750) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 6789068428839538032652) (lf 1581247) (lf 1581247)) (lf 16577781975) (lf 13086867472)) (node (node (lf 1826971) (lf 127558314950719) (lf 1826971) (lf 1826971)) (node (lf 14698602707) (lf 8560136008302017871892) (lf 14698602707) (lf 14698602707)) (lf 1056863) (lf 1135007172595253302)) (node (node (lf 11142328850567594819598) (lf 1004403883919212594) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106390194929471084095537184) (lf 828760193877082162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3473693) (lf 1134992876326060048))) (node (node (node (lf 10537246853) (lf 138546787385368) (lf 10537246853) (lf 10537246853)) (node (lf 136352328261814) (lf 747672310840082440) (lf 136352328261814) (lf 136352328261814)) (lf 7449731119) (lf 3342691)) (node (node (lf 3959660571) (lf 9298023806540972556346) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 9002812825677532119052) (lf 565315) (lf 565315)) (lf 136905641238713) (lf 105564055535640)) (node (node (lf 12953329821) (lf 1099000913752653832) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215052822) (lf 801731999311478822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023663) (lf 107215269396544)) (node (node (lf 133603213631667) (lf 101160975851576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990891) (lf 8560199075189475590194) (lf 1990891) (lf 1990891)) (lf 3506479) (lf 981890277923356688))))) (node (node (node (node (node (lf 155655) (lf 6443089936) (lf 155655) (lf 155655)) (node (lf 8929061901273685835922) (lf 1044957721445335096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 1098976173398655026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 1140973575) (lf 7895990175650529263644) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550665770) (lf 6567806576947399835656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 70926084186217) (lf 3342701)) (node (node (lf 6107389979) (lf 1135009369001033786) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 828739303424589836) (lf 1663171) (lf 1663171)) (lf 1121531563521933496) (lf 117660831105048)) (node (node (lf 1368103) (lf 122604942491660) (lf 1368103) (lf 1368103)) (node (lf 1108007568553853078) (lf 828753595465138214) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473) (lf 1116999922857476160))) (node (node (node (lf 7158066364012550996100) (lf 85768349646872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 14966030404) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 1062950674377506872) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 5570207763) (lf 9298122869240100470812) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 7748461248061741924360) (lf 1548349) (lf 1548349)) (lf 16577880275) (lf 3506553)) (node (node (lf 103914386186389) (lf 9298140903429819285568) (lf 103914386186389) (lf 103914386186389)) (node (lf 1908873) (lf 8560036929110215540756) (lf 1908873) (lf 1908873)) (lf 16846250171) (lf 89620667285532)) (node (node (lf 7046750217) (lf 1004396186532397094) (lf 7046750217) (lf 7046750217)) (node (lf 104576584825608357357961242) (lf 945847186716393510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075) (lf 119859854442586))) (node (node (node (lf 13355835527) (lf 1135007169977434136) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1099000918718709842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742795) (lf 945859281344299068) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 1946329107) (lf 1116988373153202222) (lf 1946329107) (lf 1946329107)) (node (lf 16980091067) (lf 1098953083654275080) (lf 16980091067) (lf 16980091067)) (lf 2023543) (lf 3539327)) (node (node (lf 221199) (lf 1117010363386036310) (lf 221199) (lf 221199)) (node (lf 15839346828) (lf 7305739396888977145876) (lf 15839346828) (lf 15839346828)) (lf 141304224719037) (lf 1116999921649516590)) (node (node (lf 1400973) (lf 1004400584847409194) (lf 1400973) (lf 1400973)) (node (lf 1567320846489067548) (lf 7453313361573549899818) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3457297) (lf 117653515730960))) (node (node (node (lf 13624369291) (lf 138546787237912) (lf 13624369291) (lf 13624369291)) (node (lf 991289) (lf 6567707497755597504520) (lf 991289) (lf 991289)) (node (lf 200119438647402) (lf 108857825886278) (lf 200119438647402) (lf 200119438647402)) (lf 3277149)) (node (node (lf 48930482233365) (lf 864791191529979958) (lf 48930482233365) (lf 48930482233365)) (node (lf 11806208975238779568160) (lf 747674509863337996) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 66528306077785) (lf 10939662352)) (node (node (lf 1318945) (lf 1004400582565707784) (lf 1318945) (lf 1318945)) (node (lf 1999058) (lf 8707908119275567382548) (lf 1999058) (lf 1999058)) (lf 909375) (lf 107214866743354)) (node (node (lf 16040452239) (lf 122607492595762) (lf 16040452239) (lf 16040452239)) (node (lf 942187) (lf 846774591044419634) (lf 942187) (lf 942187)) (lf 3440927) (lf 981880382318559248)))) (node (node (node (node (lf 1138821) (lf 119853210615824) (lf 1138821) (lf 1138821)) (node (lf 7852236851) (lf 1004413780195098684) (lf 7852236851) (lf 7852236851)) (node (lf 134156258181349) (lf 7305757431078695960632) (lf 134156258181349) (lf 134156258181349)) (lf 3473719)) (node (node (lf 5301985295) (lf 9150368772665060474908) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 6789203534629336137736) (lf 103916399648923) (lf 103916399648923)) (lf 1657395039200723048) (lf 3441009)) (node (node (lf 14698127515) (lf 105559559356480) (lf 14698127515) (lf 14698127515)) (node (lf 21743837250) (lf 8560136003903971360780) (lf 21743837250) (lf 21743837250)) (lf 8389615707) (lf 13087014936)) (node (node (lf 127005875364007) (lf 1004393986301149204) (lf 127005875364007) (lf 127005875364007)) (node (lf 66526426882073) (lf 8560118003799113007142) (lf 66526426882073) (lf 66526426882073)) (lf 8658067521) (lf 117660831105102))) (node (node (node (lf 81373256810629) (lf 95662746484760) (lf 81373256810629) (lf 81373256810629)) (node (lf 101717107957927) (lf 122608834805830) (lf 101717107957927) (lf 101717107957927)) (node (lf 15503777959) (lf 8560235107285029503032) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 10134659219) (lf 1134992876326748188) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 8707691939896383438856) (lf 4094124061) (lf 4094124061)) (lf 16309182643) (lf 3375485)) (node (node (lf 103914654638221) (lf 1116998268758130752) (lf 103914654638221) (lf 103914654638221)) (node (lf 50033081278475) (lf 6789167512429386874900) (lf 50033081278475) (lf 50033081278475)) (lf 68727732084845) (lf 107212853608476)) (node (node (lf 1400875) (lf 1004403883113906214) (lf 1400875) (lf 1400875)) (node (lf 138003407855771) (lf 1044926379995103270) (lf 138003407855771) (lf 138003407855771)) (lf 3260675) (lf 13087146080))) (node (node (node (lf 1122313) (lf 1116994970222805016) (lf 1122313) (lf 1122313)) (node (lf 3825655833) (lf 127558314950748) (lf 3825655833) (lf 3825655833)) (node (lf 16846266603) (lf 8560181066288524214332) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 10537312389) (lf 9298122879135705120814) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472861) (lf 1044909887320686600) (lf 139101174472861) (lf 139101174472861)) (lf 7986667575) (lf 95668450738192)) (node (node (lf 1319067) (lf 1135026961187209306) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 8707691946493453205524) (lf 1728595) (lf 1728595)) (lf 1153060609606975676) (lf 981884785264377910)) (node (node (lf 1941693) (lf 1004411579963850794) (lf 1941693) (lf 1941693)) (node (lf 778327) (lf 8707691958588081111082) (lf 778327) (lf 778327)) (lf 3326229) (lf 136347495104528))) (node (node (node (lf 15944059559947) (lf 1117010363385823256) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023577) (lf 8707529810309797806088) (lf 66524816023577) (lf 66524816023577)) (lf 1941739) (lf 3440993)) (node (node (lf 48932092846089) (lf 1116992771199713334) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 6789203536828359393292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 113643491687329514818043960) (lf 89620666875928)) (node (node (lf 6509830173) (lf 1004411577682149384) (lf 6509830173) (lf 6509830173)) (node (lf 1761367) (lf 6936741474914936373286) (lf 1761367) (lf 1761367)) (lf 2105583) (lf 105564055650368)) (node (node (lf 1466419) (lf 1098983324385181746) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 9002857882564526833714) (lf 1990885) (lf 1990885)) (lf 3162411) (lf 1135002771930857488)))) (node (node (node (node (lf 1138823) (lf 138546787385360) (lf 1138823) (lf 1138823)) (node (lf 499769) (lf 1044938474622804028) (lf 499769) (lf 499769)) (node (lf 7047274535) (lf 8560136028093227171896) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 9346855575561) (lf 864776895597117468) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109995) (lf 801715506368626696) (lf 138001260109995) (lf 138001260109995)) (lf 7986896947) (lf 3539313)) (node (node (lf 18143888187405) (lf 8043744292016778559552) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 9003074034455920082956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8255135803) (lf 138549404860440)) (node (node (lf 1035927981531652258) (lf 1004406080929234964) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1549304248956297240) (lf 7305757421183091310630) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 8657969249) (lf 136350381572174))) (node (node (node (lf 4764803079) (lf 95665028186136) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 122609103208522) (lf 135802102669479) (lf 135802102669479)) (node (lf 8121098345) (lf 1098979471933505592) (lf 8121098345) (lf 8121098345)) (lf 3260741)) (node (node (lf 12013723795) (lf 819750797209681966) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 7453331357280361742344) (lf 8389140541) (lf 8389140541)) (lf 1675407239156768882) (lf 3506557)) (node (node (lf 846764701413228692) (lf 1117010363385823310) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15772377291) (lf 6789203541226405904404) (lf 15772377291) (lf 15772377291)) (lf 68727329366077) (lf 107214061289518)) (node (node (lf 1342130966965346314) (lf 1004413778718703654) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1126021967331803290) (lf 9003056034351061729318) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457287) (lf 138549404860528))) (node (node (node (lf 1138699) (lf 981890277923356696) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 1099005867393450088) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040943787) (lf 1098981670956761148) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 5838675991) (lf 95665028595758) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 9003056017858387312648) (lf 516155) (lf 516155)) (lf 16712130743) (lf 105557613084688)) (node (node (lf 1269911) (lf 1135043453861691504) (lf 1269911) (lf 1269911)) (node (lf 12470404365078690807826) (lf 7453331363877431509012) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1056891) (lf 107214598438966)) (node (node (lf 1433647) (lf 122606955757610) (lf 1433647) (lf 1433647)) (node (lf 70925010313305) (lf 93464394498090) (lf 70925010313305) (lf 70925010313305)) (lf 3375389) (lf 864776894657298448))) (node (node (node (lf 10537246859) (lf 1135026961187029016) (lf 10537246859) (lf 10537246859)) (node (lf 136352328261814) (lf 6789149491433807593480) (lf 136352328261814) (lf 136352328261814)) (lf 1957999) (lf 3539297)) (node (node (lf 84628054252200188107210760) (lf 864793388271534138) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526433) (lf 801717705660317708) (lf 12953526433) (lf 12953526433)) (lf 136905775456441) (lf 107214597963800)) (node (node (lf 4362346513) (lf 122604674056200) (lf 4362346513) (lf 4362346513)) (node (lf 65426915254343) (lf 6936777503711955402790) (lf 65426915254343) (lf 65426915254343)) (lf 2056431) (lf 981891934036115520)) (node (node (lf 63225878470707) (lf 1004411580903374904) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990887) (lf 1044932977064706098) (lf 1990887) (lf 1990887)) (lf 3326251) (lf 1135009369000722448)))) (node (node (node (node (lf 1204363) (lf 837755296490422296) (lf 1204363) (lf 1204363)) (node (lf 958525) (lf 122609103093828) (lf 958525) (lf 958525)) (node (lf 16040927463) (lf 945857082321043512) (lf 16040927463) (lf 16040927463)) (lf 3326269)) (node (node (lf 1224996691971784712) (lf 9150449837458353291292) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227824150620029098) (lf 6936804508817045258248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577896691) (lf 3252619)) (node (node (lf 51131384569869) (lf 9298122889031309770816) (lf 51131384569869) (lf 51131384569869)) (node (lf 14430036103) (lf 6936723450620822208532) (lf 14430036103) (lf 14430036103)) (lf 16980598971) (lf 819744752848519196)) (node (node (lf 466983) (lf 1004418175557320724) (lf 466983) (lf 466983)) (node (lf 51133398278171) (lf 846767995585265702) (lf 51133398278171) (lf 51133398278171)) (lf 17249050817) (lf 117660831187030))) (node (node (node (lf 10134560903) (lf 100060793061400) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 122609640079442) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136355080093924) (lf 8707908139066776682552) (lf 136355080093924) (lf 136355080093924)) (lf 3211591)) (node (node (lf 14161436819) (lf 9150449847353957941294) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 8560136001704948105224) (lf 12953559227) (lf 12953559227)) (lf 16980582645) (lf 3408255)) (node (node (lf 270363) (lf 9150566962934502342742) (lf 270363) (lf 270363)) (node (lf 1941707) (lf 8707664924895688933396) (lf 1941707) (lf 1941707)) (lf 114852675792889672658288700) (lf 107214061436974)) (node (node (lf 12550758539) (lf 1044957720237375526) (lf 12550758539) (lf 12550758539)) (node (lf 68725718605853) (lf 801734198066298922) (lf 68725718605853) (lf 68725718605853)) (lf 3326221) (lf 100059182202896))) (node (node (node (lf 5033271307) (lf 1135012667535654936) (lf 5033271307) (lf 5033271307)) (node (lf 532537) (lf 6936606350433440595976) (lf 532537) (lf 532537)) (node (lf 9224444023324234301610) (lf 9003056046445689634876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293529)) (node (node (lf 12282159239) (lf 1135002771931398190) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 6936642381429482881036) (lf 1564859) (lf 1564859)) (lf 16577781943) (lf 117658683621392)) (node (node (lf 1237135) (lf 1004379691844468744) (lf 1237135) (lf 1237135)) (node (lf 16309215443) (lf 8707709960891962720276) (lf 16309215443) (lf 16309215443)) (lf 1056831) (lf 864793393975787578)) (node (node (lf 11745452199) (lf 1004406082942500914) (lf 11745452199) (lf 11745452199)) (node (lf 12987084341976450695200) (lf 828760194145517618) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077) (lf 819750793317302288))) (node (node (node (lf 1155205) (lf 136347495825432) (lf 1155205) (lf 1155205)) (node (lf 16644571321) (lf 747672311108517896) (lf 16644571321) (lf 16644571321)) (lf 16040943791) (lf 3211625)) (node (node (lf 6107144219) (lf 102261024473146) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 6936804511016068513804) (lf 581699) (lf 581699)) (lf 141303956185273) (lf 107215269134360)) (node (node (lf 12886220956) (lf 1004384090159480844) (lf 12886220956) (lf 12886220956)) (node (lf 118211661586583) (lf 8560090982201348735014) (lf 118211661586583) (lf 118211661586583)) (lf 2023647) (lf 105564055928896)) (node (node (lf 837769598262853778) (lf 105015709204536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925315) (lf 945853784188928050) (lf 1925315) (lf 1925315)) (lf 3522863) (lf 105559559241744))))) (node (node (node (node (node (lf 155659) (lf 136347495546896) (lf 155659) (lf 155659)) (node (lf 466995) (lf 1062972119954849848) (lf 466995) (lf 466995)) (node (lf 15906709733) (lf 9003056040948131495986) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 3154255887) (lf 8043564128240474112028) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 6789167505832317108232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13577380161132323242088) (lf 3285391)) (node (node (lf 10537361555) (lf 1135009369001164858) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 8560117989505461846028) (lf 1728707) (lf 1728707)) (lf 1153058410315186360) (lf 119857706909720)) (node (node (lf 3691372583) (lf 1044957718492545036) (lf 3691372583) (lf 3691372583)) (node (lf 9076798001593970114710) (lf 7305739406784581795878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067577) (lf 1135012670153392192))) (node (node (node (lf 9463472261) (lf 85769423388696) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855654) (lf 127558314950724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16040911015) (lf 1098979471933341752) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 5570224147) (lf 981870488190664732) (lf 5570224147) (lf 5570224147)) (node (lf 4362575931) (lf 828737104132898824) (lf 4362575931) (lf 4362575931)) (lf 16577880243) (lf 3539321)) (node (node (lf 103914386186381) (lf 105560633245760) (lf 103914386186381) (lf 103914386186381)) (node (lf 15570878600) (lf 8707610881700160389140) (lf 15570878600) (lf 15570878600)) (lf 16846119099) (lf 89620667432988)) (node (node (lf 466953) (lf 860285396503117862) (lf 466953) (lf 466953)) (node (lf 104576584825608357357895706) (lf 91265639677990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3219847) (lf 119857707090010))) (node (node (node (lf 11208417415) (lf 864793387331960856) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 14966030424) (lf 1515577) (lf 1515577)) (node (lf 7315742763) (lf 103359999148092) (lf 7315742763) (lf 7315742763)) (lf 3342667)) (node (node (lf 1946361877) (lf 1135002771931119662) (lf 1946361877) (lf 1946361877)) (node (lf 139100906021021) (lf 909801897425715208) (lf 139100906021021) (lf 139100906021021)) (lf 8121147479) (lf 10938941456)) (node (node (lf 778267) (lf 9298276023513268551766) (lf 778267) (lf 778267)) (node (lf 12322920488879339946054) (lf 828743701202665492) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139104664527037) (lf 1135002774548742190)) (node (node (lf 1941675) (lf 828755794152849450) (lf 1941675) (lf 1941675)) (node (lf 1826911) (lf 828755795830571050) (lf 1826911) (lf 1826911)) (lf 3490065) (lf 119852807421968))) (node (node (node (lf 13624500363) (lf 981902372551442456) (lf 13624500363) (lf 13624500363)) (node (lf 8120639513) (lf 6789068426640514777096) (lf 8120639513) (lf 8120639513)) (node (lf 200119438671981) (lf 1099005860212703320) (lf 200119438671981) (lf 200119438671981)) (lf 3318163)) (node (node (lf 31337759285257) (lf 9150449851752004452406) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 8560036924712169029644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 70926621024345) (lf 13087146000)) (node (node (lf 2214830105) (lf 828737102455177224) (lf 2214830105) (lf 2214830105)) (node (lf 1720468) (lf 9003056024455457079316) (lf 1720468) (lf 1720468)) (lf 115457138689183988937637950) (lf 102265521045562)) (node (node (lf 8781505959233624260750) (lf 122607492628530) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1594336947366314050) (lf 846774592386596914) (lf 1594336947366314050) (lf 1594336947366314050)) (lf 3473695) (lf 95663954444304)))) (node (node (node (node (lf 1204357) (lf 1135026961187029008) (lf 1204357) (lf 1204357)) (node (lf 417813) (lf 1004418178241675324) (lf 417813) (lf 417813)) (node (lf 1892455) (lf 7748479288848530505784) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 11745222795) (lf 9297942725255005323292) (lf 11745222795) (lf 11745222795)) (node (lf 138001394393267) (lf 6936777487219280986120) (lf 138001394393267) (lf 138001394393267)) (lf 1657395039200706664) (lf 3457393)) (node (node (lf 14698373275) (lf 105560633098304) (lf 14698373275) (lf 14698373275)) (node (lf 21743837250) (lf 9002857861673805905932) (lf 21743837250) (lf 21743837250)) (lf 8389615675) (lf 10939662360)) (node (node (lf 127005338427527) (lf 1004396185324437524) (lf 127005338427527) (lf 127005338427527)) (node (lf 66526963769369) (lf 8707691956389057855526) (lf 66526963769369) (lf 66526963769369)) (lf 8658034801) (lf 10939531342))) (node (node (node (lf 1105927) (lf 963865983540641816) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 1044957722384859206) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076870068535266164902) (lf 101161244491832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821)) (node (node (lf 10403094675) (lf 819750794927980590) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 9002839845076273135624) (lf 8389107771) (lf 8389107771)) (lf 2007157) (lf 3391869)) (node (node (lf 103914386137229) (lf 1135012667536048192) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175256455500754599946) (lf 6936741465019331723284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727732019261) (lf 1116982328255512604)) (node (node (lf 1342104577880973322) (lf 91265841004582) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1126021967331868874) (lf 1098969576328855590) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3285391) (lf 136352529055840))) (node (node (node (lf 1140924423) (lf 1135009369000722456) (lf 1140924423) (lf 1140924423)) (node (lf 8120639543) (lf 129757338239068) (lf 8120639543) (lf 8120639543)) (node (lf 15906726091) (lf 8560199080687033729084) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 85771907383428) (lf 981880382721572910) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 1098953083654438920) (lf 16980091037) (lf 16980091037)) (lf 16712130803) (lf 100066497314832)) (node (node (lf 1319063) (lf 136347495825504) (lf 1319063) (lf 1319063)) (node (lf 50033618214931) (lf 9002839851673342902292) (lf 50033618214931) (lf 50033618214931)) (lf 1153060609606910140) (lf 100066497658934)) (node (node (lf 1941645) (lf 1004413778987139114) (lf 1941645) (lf 1941645)) (node (lf 778319) (lf 9002839863767970807850) (lf 778319) (lf 778319)) (lf 3424537) (lf 138546786795536))) (node (node (node (lf 147335631970314) (lf 1135024762163740696) (lf 147335631970314) (lf 147335631970314)) (node (lf 8120639513) (lf 9002677715489687502856) (lf 8120639513) (lf 8120639513)) (lf 16980484325) (lf 3473761)) (node (node (lf 84626873552489231146975240) (lf 100063075106870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559225) (lf 6936777489418304241676) (lf 12953559225) (lf 12953559225)) (lf 113643749955257345633878072) (lf 95668450738200)) (node (node (lf 2214797329) (lf 1004413776705437704) (lf 2214797329) (lf 2214797329)) (node (lf 48934106587207) (lf 765703202292449318) (lf 48934106587207) (lf 48934106587207)) (lf 2105567) (lf 105558351306816)) (node (node (lf 3959873587) (lf 1099000916571226162) (lf 3959873587) (lf 3959873587)) (node (lf 1876163) (lf 909824986230325298) (lf 1876163) (lf 1876163)) (lf 3244331) (lf 864791188308672528)))) (node (node (node (node (lf 1204359) (lf 136347495825424) (lf 1204359) (lf 1204359)) (node (lf 466965) (lf 1044957721713770556) (lf 466965) (lf 466965)) (node (lf 7449927751) (lf 8707709980683172020280) (lf 7449927751) (lf 7449927751)) (lf 3440955)) (node (node (lf 18143082815497) (lf 7896071240443822080028) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260109979) (lf 8560090965708674318344) (lf 138001260109979) (lf 138001260109979)) (lf 8255332435) (lf 3539315)) (node (node (lf 33537050976269) (lf 963875879816708160) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 6272640663966070390804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980599027) (lf 138546787147800)) (node (node (lf 1035923583015338118) (lf 122605479165972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1794139) (lf 7453331373773036159014) (lf 1794139) (lf 1794139)) (lf 8657969217) (lf 136352529055822))) (node (node (node (lf 4765048839) (lf 1116988373152940056) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 122609103241290) (lf 100617327796375) (lf 100617327796375)) (node (lf 1621361844068098150) (lf 1044936275599786040) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3293509)) (node (node (lf 14161207443) (lf 9297978763947629002798) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 7748479262460251439112) (lf 68723839311901) (lf 68723839311901)) (lf 139104933028083) (lf 3539325)) (node (node (lf 846764701413228684) (lf 119853210615886) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14698504331) (lf 6936777493816350752788) (lf 14698504331) (lf 14698504331)) (lf 68727329235005) (lf 963865988708352046)) (node (node (lf 10994736881380318601226) (lf 1004418176765280294) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 9224371956382669815962) (lf 9003074048749571244070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765) (lf 138551552344176))) (node (node (node (lf 1006739467) (lf 105559559241752) (lf 1006739467) (lf 1006739467)) (node (lf 3825655833) (lf 1099008066416705644) (lf 3825655833) (lf 3825655833)) (node (lf 16846250187) (lf 1044938474623041596) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 5838921751) (lf 1116988373153349678) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 9003074032256896827400) (lf 516151) (lf 516151)) (lf 16577880279) (lf 107215269134352)) (node (node (lf 1269903) (lf 122605479125012) (lf 1269903) (lf 1269903)) (node (lf 12470512451469747699730) (lf 846758099712180244) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1056887) (lf 1116992774085738550)) (node (node (lf 11142328850567594852390) (lf 1044957720505810986) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555800609) (lf 6936804531906789441586) (lf 53332555800609) (lf 53332555800609)) (lf 3391773) (lf 981870486713761808))) (node (node (node (lf 1155211) (lf 7516979224) (lf 1155211) (lf 1155211)) (node (lf 136352328261814) (lf 6936723444023752441864) (lf 136352328261814) (lf 136352328261814)) (lf 7584211023) (lf 3162467)) (node (node (lf 84628054252200188107194376) (lf 864793389479493690) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17248559289) (lf 8560090967907697573900) (lf 17248559289) (lf 17248559289)) (lf 141303956283625) (lf 102265520603160)) (node (node (lf 6509830161) (lf 1044957718224109576) (lf 6509830161) (lf 6509830161)) (node (lf 48934106488855) (lf 801731997700866086) (lf 48934106488855) (lf 48934106488855)) (lf 2056415) (lf 105564055797824)) (node (node (lf 11289920815357227327506) (lf 1004413779926663224) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1892547) (lf 1098976173398458418) (lf 1892547) (lf 1892547)) (lf 3359023) (lf 105558351282192)))) (node (node (node (node (lf 1335435) (lf 864776894657298456) (lf 1335435) (lf 1335435)) (node (lf 958485) (lf 122609640030276) (lf 958485) (lf 958485)) (node (lf 16577798375) (lf 101160975892536) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1224996691971768328) (lf 9298023790048298139676) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150620029082) (lf 828737102790721544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846332147) (lf 3375481)) (node (node (lf 85837127663781805736280084) (lf 981890278326222912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 747678906567671828) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846315739) (lf 837759151358033948)) (node (node (lf 319497) (lf 122605479362580) (lf 319497) (lf 319497)) (node (lf 67626206978123) (lf 8560136018197622521894) (lf 67626206978123) (lf 67626206978123)) (lf 17249018049) (lf 1117010368419266646))) (node (node (node (lf 11208302727) (lf 100062001020952) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 122609640112210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925227) (lf 9003056044246666379320) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 963865983540903982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187741) (lf 8707709954294892953608) (lf 106115557187741) (lf 106115557187741)) (lf 16712114405) (lf 3441023)) (node (node (lf 270359) (lf 9298140915524447191126) (lf 270359) (lf 270359)) (node (lf 1663117) (lf 9002812830075578630164) (lf 1663117) (lf 1663117)) (lf 114852675792889672121417788) (lf 95668451278894)) (node (node (lf 15772115115) (lf 1062972118746890278) (lf 15772115115) (lf 15772115115)) (node (lf 68725987057693) (lf 8560090984400371990570) (lf 68725987057693) (lf 68725987057693)) (lf 3375377) (lf 102258473893904))) (node (node (node (lf 5033517067) (lf 117653516173336) (lf 5033517067) (lf 5033517067)) (node (lf 4362543129) (lf 8559919828922833928200) (lf 4362543129) (lf 4362543129)) (node (lf 1941613) (lf 6174736452) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 14429642887) (lf 9298276001523035996206) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 6567788564747913576460) (lf 1564855) (lf 1564855)) (lf 16577650871) (lf 119857706909712)) (node (node (lf 1826967) (lf 1004384089891045384) (lf 1826967) (lf 1826967)) (node (lf 16309248211) (lf 9002857866071852417044) (lf 16309248211) (lf 16309248211)) (lf 1007735) (lf 102265520767034)) (node (node (lf 16040452267) (lf 122607492431922) (lf 16040452267) (lf 16040452267)) (node (lf 12987084341976450662432) (lf 8560118010396182773810) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3522845) (lf 837765192095219728))) (node (node (node (lf 1286285) (lf 138546787516440) (lf 1286285) (lf 1286285)) (node (lf 1531963) (lf 8560036922513145774088) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 3178861)) (node (node (lf 3959644179) (lf 1135009369000886330) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 828739301813977100) (lf 614467) (lf 614467)) (lf 1153058410315284712) (lf 10939383832)) (node (node (lf 1368227) (lf 1004393985764278284) (lf 1368227) (lf 1368227)) (node (lf 1108007568553951430) (lf 8707664934791293583398) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1958111) (lf 107215269527616)) (node (node (lf 1089973376620322978) (lf 122607895248952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925283) (lf 97862709608498) (lf 1925283) (lf 1925283)) (lf 3277107) (lf 105560632983568))))) (node (node (node (node (node (lf 1161964988953346054) (lf 117654187327504) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 3825623061) (lf 1099000916973879352) (lf 3825623061) (lf 3825623061)) (node (lf 16443580645) (lf 9003074055346641010738) (lf 16443580645) (lf 16443580645)) (lf 3408183)) (node (node (lf 5301739535) (lf 783712103512260636) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550600218) (lf 6936741458422261956616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1657386792662171752) (lf 3375473)) (node (node (lf 10537361547) (lf 963875879145553984) (lf 10537361547) (lf 10537361547)) (node (lf 21743837250) (lf 8707691942095406694412) (lf 21743837250) (lf 21743837250)) (lf 1153058410180968632) (lf 119859854393368)) (node (node (lf 3154436103) (lf 1099000914021089292) (lf 3154436103) (lf 3154436103)) (node (lf 66526963769431) (lf 828753596807315494) (lf 66526963769431) (lf 66526963769431)) (lf 8658067569) (lf 1135014321366990912))) (node (node (node (lf 10000343173) (lf 1116978477548142616) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 134155384815684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781959) (lf 891813887195267128) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 5570256915) (lf 85769423945756) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026781) (lf 828737104401334280) (lf 35738222026781) (lf 35738222026781)) (lf 16846315731) (lf 3187075)) (node (node (lf 88521223348365) (lf 1116998268757999680) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 9002758786880050085908) (lf 1663051) (lf 1663051)) (lf 9298289549712696230074) (lf 85768349966364)) (node (node (lf 860217) (lf 1004400584578973734) (lf 860217) (lf 860217)) (node (lf 138003407855819) (lf 1044926379994939430) (lf 138003407855819) (lf 138003407855819)) (lf 3227907) (lf 1117012567442522202))) (node (node (node (lf 13356032135) (lf 963872580610506776) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 127558314950744) (lf 4362543159) (lf 4362543159)) (node (lf 7181262891) (lf 1044938474622844988) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 1243008891927830546) (lf 963865984212058158) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12953559197) (lf 945830694444744712) (lf 12953559197) (lf 12953559197)) (lf 8121147447) (lf 13086425104)) (node (node (lf 188431) (lf 119854284406874) (lf 188431) (lf 188431)) (node (lf 12322920488879339945998) (lf 828743701471100948) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1153060609606975724) (lf 837769597188259894)) (node (node (lf 15906349227) (lf 1004403883382341674) (lf 15906349227) (lf 15906349227)) (node (lf 794719) (lf 828755796099006506) (lf 794719) (lf 794719)) (lf 3522833) (lf 6442647568))) (node (node (node (lf 7453250302387237781643) (lf 117654187327512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543129) (lf 6936642379230459625480) (lf 4362543129) (lf 4362543129)) (node (lf 16980484331) (lf 9003074085033454960744) (lf 16980484331) (lf 16980484331)) (lf 3375457)) (node (node (lf 48929945329673) (lf 9298023804341949300790) (lf 48929945329673) (lf 48929945329673)) (node (lf 96718788228421268288241696) (lf 9002758782482003574796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 113643749955258445950943288) (lf 136350381572112)) (node (node (lf 2214830097) (lf 1004403881100640264) (lf 2214830097) (lf 2214830097)) (node (lf 16376283284) (lf 6567806593440074252326) (lf 16376283284) (lf 16376283284)) (lf 2105595) (lf 107214866874426)) (node (node (lf 1581231) (lf 1044957721042681906) (lf 1581231) (lf 1581231)) (node (lf 1892581) (lf 846774592655032370) (lf 1892581) (lf 1892581)) (lf 3490079) (lf 95665028186128)))) (node (node (node (node (lf 1335429) (lf 7516979216) (lf 1335429) (lf 1335429)) (node (lf 958515) (lf 122608163684412) (lf 958515) (lf 958515)) (node (lf 7449944167) (lf 846777890921480248) (lf 7449944167) (lf 7449944167)) (lf 3522871)) (node (node (lf 11745222791) (lf 7084387479601361141788) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393243) (lf 801715505026449416) (lf 138001394393243) (lf 138001394393243)) (lf 1990771) (lf 3482023)) (node (node (lf 1286173) (lf 1116998268757852224) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1044912086343974924) (lf 1630279) (lf 1630279)) (lf 8255332411) (lf 13087146008)) (node (node (lf 127005875298439) (lf 1004400583371014164) (lf 127005875298439) (lf 127005875298439)) (node (lf 1549304248956297302) (lf 9002839861568947552294) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8658034785) (lf 13087014990))) (node (node (node (lf 1543577607) (lf 981880382318559256) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669491) (lf 1099000917913403462) (lf 135802102669491) (lf 135802102669491)) (node (lf 1908841) (lf 1044936275599753272) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 12013707411) (lf 7896026214343152943150) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 846751501300236296) (lf 68723570860061) (lf 68723570860061)) (lf 8389566579) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 9298276011418640646208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 7453250299084138692628) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 70926889492573) (lf 819750800632234030)) (node (node (lf 1342130966965370923) (lf 122606687125542) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 999919527894007962) (lf 1044926379995136038) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163) (lf 138549404860512))) (node (node (node (lf 1677860873) (lf 105558351282200) (lf 1677860873) (lf 1677860873)) (node (lf 4362543159) (lf 134155384815708) (lf 4362543159) (lf 4362543159)) (node (lf 15906726059) (lf 8560235109484052758588) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 1237015) (lf 981880383795314734) (lf 1237015) (lf 1237015)) (node (lf 1135012671898730652) (lf 1044909887320719368) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16712130791) (lf 102265520603152)) (node (node (lf 1319055) (lf 138546787516512) (lf 1319055) (lf 1319055)) (node (lf 63227757748243) (lf 846758098370002964) (lf 63227757748243) (lf 63227757748243)) (lf 1139548161054703804) (lf 107214598307894)) (node (node (lf 15906349197) (lf 1004418177033715754) (lf 15906349197) (lf 15906349197)) (node (lf 1827035) (lf 7453331375972059414570) (lf 1827035) (lf 1827035)) (lf 3473689) (lf 783712100156669968))) (node (node (node (lf 147336437276682) (lf 119853210615832) (lf 147336437276682) (lf 147336437276682)) (node (lf 136902151184567) (lf 6272640657369000624136) (lf 136902151184567) (lf 136902151184567)) (lf 1941733) (lf 3490145)) (node (node (lf 84628054144109948558278664) (lf 1116992771199860790) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559201) (lf 801717704049704972) (lf 12953559201) (lf 12953559201)) (lf 136905775554793) (lf 107214061027352)) (node (node (lf 4362346521) (lf 1004418174752014344) (lf 4362346521) (lf 4362346521)) (node (lf 65426915254355) (lf 8560054953404329705510) (lf 65426915254355) (lf 65426915254355)) (lf 2105535) (lf 107215269249088)) (node (node (lf 3959840787) (lf 846777889243758648) (lf 3959840787) (lf 3959840787)) (node (lf 1876131) (lf 945853783786160178) (lf 1876131) (lf 1876131)) (lf 3260715) (lf 1116992771199516688)))) (node (node (node (node (lf 1335431) (lf 783712100156669976) (lf 1335431) (lf 1335431)) (node (lf 958521) (lf 1099000917242314812) (lf 958521) (lf 958521)) (node (lf 7986798663) (lf 9002857885863061717048) (lf 7986798663) (lf 7986798663)) (lf 3506491)) (node (node (lf 1224988445433233416) (lf 8043645193033766928412) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001260044443) (lf 8707664918298619166728) (lf 138001260044443) (lf 138001260044443)) (lf 7718199347) (lf 3277173)) (node (node (lf 51129237020685) (lf 963875880890449984) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 6567788569145960087572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980599019) (lf 138551552344088)) (node (node (lf 1035927981061849222) (lf 1004411578487455764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133398278219) (lf 7748479278952925855782) (lf 51133398278219) (lf 51133398278219)) (lf 8657838145) (lf 138549404860494))) (node (node (node (lf 79187223900077411688054791) (lf 1135002771930857496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 135801968418983) (lf 1044957722653294666) (lf 135801968418983) (lf 135801968418983)) (node (lf 16712016103) (lf 1062950674377703480) (lf 16712016103) (lf 16712016103)) (lf 3342661)) (node (node (lf 12013756563) (lf 837765194645454894) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 846751502642413576) (lf 8389107741) (lf 8389107741)) (lf 16712114419) (lf 3359103)) (node (node (lf 846763051944411276) (lf 136347495694414) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15772246155) (lf 801722102096216084) (lf 15772246155) (lf 15772246155)) (lf 68726792364093) (lf 981880387217866798)) (node (node (lf 12550791339) (lf 122606687289382) (lf 12550791339) (lf 12550791339)) (node (lf 68725987057755) (lf 6789203553321033809962) (lf 68725987057755) (lf 68725987057755)) (lf 3244301) (lf 85763786211344))) (node (node (node (lf 1812045835) (lf 105560632983576) (lf 1812045835) (lf 1812045835)) (node (lf 8120639543) (lf 6124949611188743929864) (lf 8120639543) (lf 8120639543)) (node (lf 16846250155) (lf 1098981670956793916) (lf 16846250155) (lf 16846250155)) (lf 3211609)) (node (node (lf 12282159251) (lf 1135002771931267118) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 6567707499954620760076) (lf 516143) (lf 516143)) (lf 16577880247) (lf 10939383824)) (node (node (lf 1564827) (lf 122608163479612) (lf 1564827) (lf 1564827)) (node (lf 12470512453668770955282) (lf 846758099980615700) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1056879) (lf 1116999922186387510)) (node (node (lf 11142328850567594852366) (lf 1099000916034355242) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12987084341976450695256) (lf 828760192534904882) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3440925) (lf 85768349646864))) (node (node (node (lf 10537246853) (lf 136347495694360) (lf 10537246853) (lf 10537246853)) (node (lf 16644513974) (lf 747672309497905160) (lf 16644513974) (lf 16644513974)) (lf 7584210991) (lf 3195235)) (node (node (lf 1269787) (lf 9150449853951027707962) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 8707664920497642422284) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141303956283577) (lf 107214866432024)) (node (node (lf 6510092321) (lf 1062972116733624328) (lf 6510092321) (lf 6510092321)) (node (lf 65426915254295) (lf 7453286337776762372134) (lf 65426915254295) (lf 65426915254295)) (lf 2056383) (lf 105559559266368)) (node (node (lf 102816619585683) (lf 1004418177973239864) (lf 102816619585683) (lf 102816619585683)) (node (lf 1892515) (lf 909824987169898546) (lf 1892515) (lf 1892515)) (lf 3408175) (lf 963875879145439248)))) (node (node (node (node (lf 1335443) (lf 963856087935844376) (lf 1335443) (lf 1335443)) (node (lf 11363716799950966112276) (lf 5906137151) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15638257863) (lf 101161244327992) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 1204243) (lf 1134992876326469660) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 7305739390291907379208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443662547) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 981890279399964736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908935) (lf 7748380189865518874644) (lf 1908935) (lf 1908935)) (lf 16846315707) (lf 864780749122306076)) (node (node (lf 860199) (lf 1044957719029415956) (lf 860199) (lf 860199)) (node (lf 51133398212635) (lf 8707709970787567370278) (lf 51133398212635) (lf 51133398212635)) (lf 141304157634752) (lf 1135024764781297750))) (node (node (node (lf 13355786375) (lf 100063074762776) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 1044957723190165586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449976939) (lf 9003074058645175894072) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 1220629) (lf 95663954706478) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 9002857859474782650376) (lf 139101174472891) (lf 139101174472891)) (lf 16980549861) (lf 3473791)) (node (node (lf 270351) (lf 117655261151318) (lf 270351) (lf 270351)) (node (lf 15906463885) (lf 6936804515414115024916) (lf 15906463885) (lf 15906463885)) (lf 139105067245805) (lf 107214061568046)) (node (node (lf 8633913991695749628042) (lf 1098983323579875366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1567305453124927516) (lf 9002812842170206535722) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3408145) (lf 105557411430416))) (node (node (node (lf 11476787339) (lf 6443089944) (lf 11476787339) (lf 11476787339)) (node (lf 8120705081) (lf 9002641686692668473352) (lf 8120705081) (lf 8120705081)) (node (lf 68727060930667) (lf 127550328897604) (lf 68727060930667) (lf 68727060930667)) (lf 3391835)) (node (node (lf 14429905047) (lf 864791189248278582) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 6789149493632830849036) (lf 1564847) (lf 1564847)) (lf 2039929) (lf 10939531280)) (node (node (lf 1826959) (lf 1004393985495842824) (lf 1826959) (lf 1826959)) (node (lf 8929206034056095482002) (lf 1044916484390289428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1007727) (lf 981886984287633466)) (node (node (lf 11745419407) (lf 1004411580500721714) (lf 11745419407) (lf 11745419407)) (node (lf 876647) (lf 8707691962986127622194) (lf 876647) (lf 876647)) (lf 3359007) (lf 95662746484752))) (node (node (node (lf 1171471) (lf 1135043453861691416) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 8707610875103090622472) (lf 33539064487979) (lf 33539064487979)) (lf 131407344877742) (lf 3244397)) (node (node (lf 6107127827) (lf 9150548933142830039098) (lf 6107127827) (lf 6107127827)) (node (lf 680003) (lf 7305739392490930634764) (lf 680003) (lf 680003)) (lf 9445854497302812360888) (lf 13086867480)) (node (node (lf 1400995) (lf 1004400582834143244) (lf 1400995) (lf 1400995)) (node (lf 999917328870719638) (lf 9002812839971183280166) (lf 999917328870719638) (lf 999917328870719638)) (lf 1958079) (lf 1116998271643877440)) (node (node (lf 1089971177395601554) (lf 122607895281720) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990851) (lf 1044932977064869938) (lf 1990851) (lf 1990851)) (lf 3375413) (lf 1116998268757737488))))))
set_option maxRecDepth 524288 in
private def p19763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e35486568bcf1a9c2f345a18d4e1682327c6a70c9d159635f85648d2b1b0c2b246798d76159233bc6c10ac919d635e85648bd31adc2b244998d2a12621f2c67707c9179e33a83e48bcb19e41f241498bce05222f1c5e50291177e2f481488b67178c0a445b18bbe052201bc5b3006d001e2d880068b5716ac00345a78b4e001a2d0c5a1000d17560b583c707b619a435785d501f20474356850d0a76199c35c861104220a161698284850f0b4c14343a387920e8a1bcc3cb06f10d161e6834486930f341a4432d85fa0cb2198c2fd06610d5e17f835687b30f1c1ec43d7878e0f5a68ec2db1a3932461e78c909a0b0b646824d0b82fa342a689c17f1a25341e16d8d06999f10ac6674d3382ea3372657c597195d339e2238ce699a312ac6684c9983023262655c2d319550c2e17d830a99770f3c65d41e585be07921d6c3cf07590ce6181833890830604420423d85ba08f2120c2dd0481090e16e824285430b6c150429b85b60a6a14cc2db0531065e0be8196832705f40c9419982fa06620fdc18103f507fe0c081fe86bf0c141af419182fa06421c2c3d107090e0e1e8838287030f441c0423b85ba08ea11fc2dd047d080e0c0820283fb06040fe4201830208020dfc17f037d0c76180831c86fb0f441be437f87a20dfa17bc2d905ed0ed61e783b487630f3c1d843af879e0eba1d9c3cf076534861808d20992f0f4464b4139830204e2650c2dd1941323e0be8c8e9a63009c68680cc9a5f101c2604d2d81e234ae33585cd8d421732694cc73032e108419245e18bc20522693c407087634961f984c08c131a8430446998c6a1a62691c03d008e0c92690c04708560c72046c08f011a008a00cc3f50032065240cc267049e206268fc16b0ce604742eec62b0bb9347628d829a87bb0f1c1ee4d1b8cd61a7e350869e9a33108421d4d17807a32a268ac3d109b20c641c14d1386061164201429d85b60a72688c03d00a117ce30e85f29a1f004400c80509a1b00540284d0b807a065a684c429084a1602683c51b053934162cd82f69a071bfc133876e9a0305f421081929913021416a84770b2632f424585f5991217d267fc08503b10a7e16d829e99fb0b6c28d829e99f7042409a4cf999de33ca67bc47d08f6100a67ac36d072133ce02c81b299e30c741924cef990a16d2676c5710ace1412675c5870a7533a616d849d09420a6a673c05d0365339624f8364994f111417c8059194d18d6332863499c710242a284c08b9718742e54c73885631ca670c59b0a991a2635686af0d11337e2c582e699bb0f1c2c983da99b714542cc858099b30c041e8831c99af13cc27d858099ab01740d84cd3834a06745c14cd181760d7a113c2d5044d32be1688cae80870c04021831c999f08ac6394ccd8c3e332e35c85f4999319a4663c6af0ba908a62638228998b122c64486468a2b145c28a84029987114423f419582fa0652639c17d18e5330620384f9087532fe23b848a997b11dc0c281d8997714741ae83b099730b342a74cb7878e05dc65783db196b189c337c6710cdd32ce16a824f195f05dc175422985aa061423b81d9028e08a2655c51302060a12652c3cf05b614942c04b458976152a09cc4ab017607fa09bc137029604e22f5c3e51966118a185c419006a0c5a0e7c1cf185e10142038c31183a30cc652830b1601073e0e7850783522a92281c5070ad2140a2d4c53108c50c2e10d8caa839f32bc618830b186616a4580821b039e303a2d4c30b186617ac60e83070c6216a42db80530036002c037821d021e03345a24cb38cfa1a9c33a4caf885e1174185840a8bd70c2c61985eb195d32c62218460995f0fbc1f6821d041e2d145ec8027015e008a656c44508c132ae0e48c0e86130c242318c9d8c6219fe34d867e8bd700f42d1c19f170d0c2e60e82f9081230c41f783e7033e06a45c38aa5007a32740ca8bc503a611146548b450432303c185862d0392168c58085eb00b206c264fcc9f0bd532a60138050993b0fbc1f3819f1939329622e8c3307de0fac17c840b194a08745ec8b45043602bc1008c0f04fa0a245e28059088a329e0d985eb0b4618b41864ca5880e328e1078c329943137406f823e8c7f18fc64fc6a70c5932765c381db0329326e08b806e993312a42928200992f137406f83808b7f14ec04d86ad0d5e16fa64ac63f0d4e16d2649c4ef09ea1602351c11700e117462e886710d45324628c83b0991f10841188045032d323605580cc8aa3110c23140ab815a02ac0b0454f8a9e159c2a84c71830231c2645c56509161adc644c6b90d0d321e353863e8c73168c31c4c858d4e17aa641c53708c53206176827a98ff111463f4651888a06c22d6c5ad0ca119ee20883148b4b169433d45fd8b5a17f231dc5a50c7531fe33e84628b5f16bc2f846438b0e122a2d7c5af0c8517b634d85ec98fb027463dc66d0b871a3c2e140dd81b203740114c7981b6035c0114c778a32042c1d84c75810a026a639c047032d0ba616882e8908302bc0ff4247848e2104132824d1071210612388e504962162123c25f048e09744204c71815e12840ff4c6f829a054c09a4c6d829e055409a4c6b845609d2586cc6d18de31aa576caed041e2c32637c217040a2faa636c21318d931ae6358c6d843608245f04c6b97aa083c60b430785f20c1a634c17705cd) (ReplayFast.packedGroup 6 0x34a669483069c5302a424b83568d4b18a43524e278b220baa500c19b140138961838c9d08c1388e1838e219a520d5270fc2db05ba36c26fac67f1be916a622285a89c270e5c1984e09822e37f26fac33100de0eec2a84989931237d470989891c120c9270ec6830aa116e62f885b91bf9327e64f83069c3732140d9419985b60b7416f81fd03f60fcc00a81989c3301640364e1788b201940df4e15888a179a709ce0713113846223832e9c1f16b431e480787160e34403480990121f2c1c488109c1b0f3404581489c171eec12987be9c130b7416f842b008e0662703c2dd05be3402702c05d088e0cc2701c05b00dd380605d84ab0405238e495825911c537fe25081fc9bfb01640374dfb888a33ca6fcc4111bef00cc18b49bf892e02a41aa49a985be0b640f449a585ba0b6413849899312269416e82d9040a09c44d4498985b60b740fe8db10942262410e89be9beb0b7416f8df3807a06426f8c47709113616159869a9aeb0b4c28685e885d305cc17444a58952129230ec08b1b090e96337861d07b604ec1d24cdf876e142c2c4816b1aea0adc66f4db982ea021c6dc83dc9bdf05c407885cd0cd60f726f6c10d0a4a0ec26f5c599097614026d6c5891b59354e6a982ea9bd303e46f3c50d050933f61618cfc9bcb136c1214de38b120edc1ed4d9182ea36426f0c17507b9377e30486148cf3184c33c4945871a0e244a24ddd88ea12226edc4c704b2139a664ccc907b135062198d409bb3037c1c24d6f82e235ba6ebc3b7105137560b880f2816b02e405a81609ba70e1c40f4dd186b20df26e7c58f02e20e346b742e782de0acc2c5825d05cd373616d810902c1372e084829e8d33042c19983b2820b01e4082802289971a6425940d581aa132a6a8c1771aa137260848d069b8f021c0b38d7518f731ec04c4dc5836e0a7a2d5c1f103de16ac2d683569b8705d41e3809b0b7a170c2d8866d01c20f726e0c359070116ce2d985cd01d936fe20484c09b7b03140b2811c9b7705ac6ba453d8a1614f230bc617023932661008c9909560ec26dcc3471b6f19243364db580fa0b0467d4105820a03240984db383da32aa6d8c0af03f536be06f83829b5b0f6466fccdf0a7536ae04380851185369e6d383590ae20ec26d4c30506060eba265c4cb044d369e1ac83af07020cd406e4da5802a03322efc5df0c99176e2ed811c9a7734ec04d45d98136176408e4da38bba047a30bc5db0c2d17de30985f68bab0ef42ea4da186b2325a6cfc06d1b3b16ec31b4d9b8aee15320dec523037a0a7a6ccc0271b2f31d40284b9b957206745cd465f8cbe19a26cac16d1b27013c04d4d91810e0262143c0f9050d363e082810700450a1e15782869b1b042c09a4d6d9ada026a695c105019204ca07ac3dd1a5603d26c5c5690ae21532341c5bb0d05145e03e847119f604d42a681070a2e36260df81d09b0f13542c04d8588f20d1a252c4a50b01360e23c81d69b0305e467d4d7f88ae06fa6bec523053d35ee1ac83b10ae20e02361c08508ee1b0a6bccd3b013135de2bc81e49aeb0ef42c483da9ae719b434685c30cce332c04284771a9732fc35081a301351a5e15a8d4a850f143414346218d2e1882659c177196535c66a184889adf0f7469580f280f301e406581309adb17342e04d6b98f60f726b4cccb0b79359e63c82409acb022c1a44d4b82d235921bcc4cb01aa0de235ac4751a950ba61748d53013117762ee86b49acb0ef46594d63807a06526b0c4210329357e08583b29abb11d41a34d5b81f60eec6acc50b0749355e0438475013606a42454557821a14941d9448d8af20e0a243c48d0aae121a6aac59505d1354e2e286269aa3165c1744d4f80d2353619383429993332408f4cb38b2e32ca6a5c087068d35262e1809a9a8f1a342454d458c521a4a6a1cd3d07b9350623a848a9a7f0f6c69ec66f0d2134ee32385bc9a7311e40ec4d0b8842342a69bc09b1a6b1b0424545d98b861762694c5ad0c6533fe28583a299bf1a5c3344cd59a6632de63d809a99670ba4313866f07b531f62f985e498eb00e401d816098d3101421d4b4598fa34ca33bc1490ced1b0e04c84890d83171c34946bf8026014235ec4051a311aee043809a8d7316241de83d88d6f186433946af81761ab625582008d530c0c678430985f20c2212bc17d1a5108a612b82288d4f0b4465b46a185ae33fa34dc2d119bd1a3e2238cd48cf70bec33d46718b2e32ca332c59916890bae16882ea83af0b5c0eb466182e631d21edc3c707b50c4e17d8312862f0bec18b41d985ae0762197c2fd065d089616a822485070b4c14141d585ae0752315c2d118d10b9e16882e685cb0b4417242e385a20b8a1aac2ff06a90c5617d831486a30bfc1a8435385fe0d4a1d2c3c907490d1e1e683468bbf18ac2ef46298c5618a230cc62b0c31183e315860e8bf718ac2fd45c78c56171a0a4c6710291176e33885da8c9719c4325461d8ce219822e2c6710b89001e30e80068c37187430d45bb8c3a16ea32dc6650cb516e633285b8806f1a3c01b468d8d1e1a32324c68f0c91180e35086028cab1a8432a46978d5e1ab232fc6af0cbd184e35786128c031abc30045e98d7217a22d8c6b90b61197635c865c8c8f1ae432346118d721842302c6b90c091a1634286968cc71a1433146598d0a19622dbc69b0b6d)) (q (ReplayFast.packedGroup 6 0xd7c24784b30a6214d410785e713d227844ed8447038e270a1aac06d07a20f3c5278355147a0c14668820f13c90d560368676814f26e46908a2a80db01b44ce899900b6029c4d08995060e18dc2dd806f0236072c4c9433f872e38a2053c05b08862654183862d0c6e18c464385bb1be901b619f831106c20d5c1df805900da291451e8a3514460bfc22383070c5a18dc642864f089a19bc4f280a9092e0d5400385e706da00b42068cd9145501b6188836106ae0efc02c81590aea15b42bd806d146228cc50d83070c5a18dc327854507c619044f084a10cde0a7c6718505048a067c053464186c228c417f8a3307a202a41aa800706da28a469089b300620c844b645458c9e321417f8059089a19bc4f080a9092e0d5400385e706da00b42068cd9145101b6223806d143a0e5c70986450c8217cc2d68e2913ba1134337406d888e0164183862d0c6e321464385bb1c261134036806f0a8a069c08782cf05da27da337c4a10bc302bc100444d84fa33ca1dfc3d1139227344e789d113a60e5c183862d190e193c70983e306a20db44e58d21033e268a1abc069038a0d0a19fc06906850cb608d806e80db18b431b8c870c9e16ec0d3819f03520cb402d806f077e2844506839700d90cb65058209014d01b62568e2900da029e4d989f513c202961158c7080db38a402d832d00de0cc403683e302ce021c1ab80a5014e0cfc1dfc11b12e6345c4dc433f878a255c10f86010bc10c462268a250cde0c4419f810f077e267c1b08a3f060e18b43278e2913ce098463880af140608ac43280cc877f0cfc0628310867f2894183833f077e292c4cf89850c6e16ec439806f13aa016c49943bf889a289419f89850cde0c441b08a3f1496291c183862d0c6e18cc32785bb0cc601bc1df800507120d4a226ca4b144a0cfc4c2844d060e18dc2dd805b0cde0e5c51f83611936267a450c3070c6e16ec037444d946e292c19f898506e2275402c8a25060e18dc2dd8873133e1134528844500de0eec184444d867e26141b889d500b20f3c226833900de002c00d810f019921ce19f8e0913090f0e6fe8d9d060d0cfe5238a4b0cde0f3c529862d0c9e21cc19f897506c200a451f836d145a3954066433f862221cc1c48a530c66198c1e883cf021e0efc1e1833f133e0d941828cd1041a279a19fc66f06c204b451f8a15072e14dc51b833f14a121ce529862d0c9e321c337897506c200a451f8873019a04b4450833f146e0e5c1a98351000a0f8c19848738cde0d8451f809f015e21ca450ca510aea15b41e88a150a9a14dc4a0807d1141294e1838a2492eb0f3c1b283d10cde127c1af80150622267c073897512b30094028493386e228da01ac03508320c52439c9e7092e0d52432c9bb004e06744ba4863871a24ca337c66f0cef0d2c1b1466f94a60f441e78a3f060a334410789e68c57034c0b883890b1234b41ec43d5807e33621cdce5706c50e661fc835e86e30f3c1b7c06508b20ce21a6c4a104010c46315834d1b06292c43c83cf10e6218c188866f12b20f141b08a47147e0dc41b783d507a60e6c1cc887d0f9a11d404386768c57360c52583cf101205440ac807d02610d3652583cf1b0620240a88159069a18ac0e481308c57292c1e78d8310120d341638e590b16219418882a3095a091405f8e5b076e18ac31183610c0628fc5128e2b043d396e525834d079e360c404812d130a0b1c72c810f10ca091442f8a25060e18dc2dd80711ca221d272cc3cf10aa1c561db8852869b292c1e78d83101205440ac8a15026a14dc0e68a508623292c5298e5b062214c40e58a50862339644cf8a4b079e360c4048e5b025a2614529810f0cde21cc38a88630192083c4f38e57147e0d341cb8a371cba08041f983f90672014c009806519b227545168dfd0622169a72eca4b1b060f3c40482c11cb7292c6c183cf101205440ac807d0269396610e8a529caf0f441e78e429cab006c00a80af19b2279c1f88e2906720e5c51b4d8390ca21ac2ba856d1b0611c42a34d83859212ec13d486b8aea15b4433c4710a9921964328a53042e280a404c80910ce21bc1de887290cf0ee41dd887890cb19bc501815d07a215ec10a8205133e279c6388a4706c209046908a3f06da28b2337c56d07a205441e7866f140621944338a4b07720edc40f886d1b0612ec435825f10a20b2c17b4d838aea15b41e8857b09fe152c43582cb04be2142451c08b1b05228645083d1079e228a729c16b127b392c1ed48a3927a0ee445148a187a20f3c1db83bd1141195e32b862e9ca3165423a81731a8f351c1754e4f88e23382726c5931a66392e69e848a8b4f16dc2d34e498b2a0b92337c3d10cde21a2349c2cd0a2d19be1e888670b26217423a83cf10ca09140a8815909161a44349866f0b8a18a4657885105da1f0c6998d91077201a409a881e9a8f351c3124e4782ee165c28583b705663614310c6210a753916058835e9c870c146684e4185da09d271fc525021a0a7a6ebc2b5055e2112410c4431c4920264108dd71045201e40388089c7b10847184e3b83b60652709c05b1c25184e30982849c73083c10e8a6280070d5400183169c6f0fcc0cb4e3580b601b2719c05b08860cba718c22b032d152628d85489c5b083454c8e2d1c5f067c5404e2d842a07fc1158aac9bb313746ec4e2b9c52) (ReplayFast.packedGroup 6 0x5c440e4d8388a606fa69ec89d0772248a448c2a505620acc4484d2d90aa059444c48ab85620acc4554d1f8012002c0484a479a7a291a68dc30506c53436276836299fb037c27682429977043465d4ce38c96189a66cc3f307f211fa668c23f047a036c0ca4ccd86b60e0265ec0290199326e0be8181047913ae68d84ea98ef1aac29d4b65883610ea30bc9cd055e03e430b4555860a0c041be44ed83020c14255840289d713b42aa84ea968b0d6c1be4b2786b6325a2eec50b01f614ec2ee811c95ef0c9c30e45a78b4e01ba536c58f07b9294e06f824290e7031415b8dbb077a19ac33485cd198e03bc0a0887294a315ac2bc84fc9497347c1ed48f184d609444784a498b260f72523c59307ad291605b81608ba314dc2998c388a5714ac2f444e981e617442744a4381be090251fcb17041e2c9a145c0b7051528f606280ec947338e4536820d153128de1078af6945b16242ea4943929a21ec1c48942945309b442b4a25808a065a50ec10d0541286e0238194942b0e343e4428b85160802506c35906c5282e2c284b109d1282601e803b0485280e2c78171071a0f72500c69f0d1503d60b880f493cf114419c431b89aa0c6a4c2c1731309279602c832c8bab0ab42ea498b8836262a4abc17512ad047e1dc811e93ab0b5c70649cf85ae32f24e6c2af1bd127261e78c769377000c4dd49bd80b2194218dc40107fe0374011831b070526ce26e8dae9347106c20e85809343108471d499f898e089a4cdc2c1133306dc71f499586b2264e08583b0931b054c0a68130931711242028402930b0b8c66686a092fb25f4602821d167125f6107820d16c925ee4c4819f14011c0e252820081e305bc07847018e021c0c201497582d205cc0b787b690232354042881092bb07b410f4957810a31ec69946a78b2e1a9a1a4c08708ea0d224aac59909f9252e0bc82f690ef11d4726411f81f6047a439c16b023921c60ba8de2823f05ac08f486f84a6094443b43e394720dc44eb43c5892e02a41b68e22865f10bc1f1832f078a000c18788648cf30db424b80a91c4119de1b689be89c7127c1af43e380060f8c1e883cf0cf2127c33b835e87c70f14108c30f085e0c920e3c4a10981000e00189b680db00346864003879e000c1e8830519a2269c1e289af085e0c1c319868500da18b40e3832f0422270424f835f002a0c3c192800d00a1071e1f183611372270427181c6800726bc6948003136919e605f836480070f141b689af00da26cc1f183070c5a18e46438317000600041988397137101b6217833d12fa01b44dc8371134626bc183833d0c6e25f42dd8e0889c7270427189b68cef003468843d5836e33f21e2c86f079e0f541f883f3064226c401e86791412286443883070c5a32140d383c5041a19dc11581fd032207fc14481d30036272c19c868f145121c619088708cf30c8410c887087ab0f5433b88730cf1252611f819687ab0f541068870927700f44ac4871936210bc49d43e3885e1034209841103520f8c1ea89b110e224ee68b832e90e70f544394871882610440d483e3081a26c410682150cee21c41e24933845607fc00a8e308cef0f4433b4873936221c601e8e3090df06a41f14679834e0f1233bc9df1a42269a1f1c3d112d634844af43c587a227cc69089aa865f01b44bd832f039a2682197c32f088611144cc837113190cbe188806d12f60f441e7832f13360c14668898f132a0f14183862d190a0f8c17c85e7038626340f88ce6865f01b44bd8311132a0cbc1e2c33d13310cbe17f83e312aa0f14183862d0c62321464385e70cfe12542488497131e19dc4c6805d19ce1a3c197833108c20c241568103050a11e424186788cef069c0cf81a91322262c1aa895c8c8b05d45a244b390e222aa194c53109650c3617c85a9193a0c32036c3110c8a01b44d08329033e345c4de454580360332036c54506ca151433b806d06220c0c1e883cf19a2263c4ca83e305f20c1c222862d190a179c0f88dfa8d0318dc2dd8e188a8b19dc18885451bfa16ec31b88728a8b01b4322867710de1114188868108c2118c22281a9034e067c218854505f20c1c3168c850bce37ec28481f1095e03e4142821f0c061852340c6810c6a21ce0d4819f060e1512438c94b0772253a437c37100d20a8c0e8467780da0dc44c68371062206a40cf89611a2e268a322c33b00d9177e05780cc8bb3059c2ec454592d2345c4d74329835225da036c06d06520da21f1c3d1082610444c58d21132d0d1e2ef834680070f8c1ef800286af021c0ba8d6b01350d5601e822b03b60642194c35500da0c442b6857b09fa0ca450d8a271442138c1e883cf06ae0e5c50e830519a20efe10789dc86af0f441e7893b12920e24438432980da0d54188832906ae138c0cf83d1136e348443243578c8a0d5a194c3110652104c208854486532924183862d190e28e41df863905f20d5c33b830f0bce0ca44e088659a2e0c92194c3cf061600d41c3838b065221ba33bc3110a8a28bc19081a312f1191620984110a8a0d8c1e883cf060a33443208d21041e277a320c20f134d15161e889c11a4228ba1abc2f906ae28e4183862d190e0efc2f38443088e29540e289d6889b0f441e78e44877f0f441e783e3091e384c7228a4286af0c1c31686330d0a0d8c0e3c2f907a20f3c1828cd10162))) (q (q (ReplayFast.packedGroup 6 0x1a6e26e8a528b7316e46fd40d5855a07b46d98ddf01a90d3e01982ff0c7216841a78df885070a0c690465f83a626f2329c20f0436087459a463d8c7a083410c8bea8c7b2d741048b3c874705ac1dc8cdd0cbe0e8a31dcce50981186644887d1111d0cb602d832c8c2b0f446c3460f86e60d1209fc1df03290276471887a812f025c09f809c8c17021c69d83488abb157414246058a363382003c2ad000d17fe2ce8ea68be7061404284770d4217966b4809a8b9309bc26985048b5b0fc41fc820119a112660bf81d0881f09a451443e987e20fa421d43e587ea0fb421d435387ee0fbc21d431382fe39fa141cc9718e509364d98a1b1485089616e80d7148a0516269823e827705bc0b987c681fb1114231403180b21682001c0fd12e600c4001819d034a26e44ff84211982293c10d81c9142100c6018897301fb0c8c00140a7889a0d8a018c98301fa293c0538a3514460dc44e98059006204066cf830680630f440ce89b91a4228ac17d837113a60164018809506760c1c526862d088a0c2464285a1036608741e181ef0c2d029e07e8a4f064e086c50881cb068500c61e880310066029a07ec003033a06944dc89ff006f10846604003862206a40cf8973065e000c527821d1a2e2672003c24d03da131c2868585096238ac302813b0bfe1a74355869b12ba282c2738539017e089430a89cd19560a1414181430282051407b80fd020211144cf86190c16183c240840f0352067c00380c70b9219fc2304007871a0e2c18980070c7a18ec2d6803707c90c4e393877702f20b1c0994007800e194c2f2803786a61262003c5f3000e06c401b847906250896258850d0b0a07b41268605098e1a742738609033e089209dc24d03da04ea302c6050c2238e26d6c3bd02d636b26d1c4bd096e100a664c16b199114ee6d1853a9d4f09bc4a5429d821a149414e4ea58d4a139a751c67d19593a8619983ac9d3f14641da451d8a3a14842014e9d83b6286a74dc67d0aa13a6622183309cfb022c73e4e9785ba134c2c04af3841e2bca74ac4d907053a4e25384a30b010e1626a8581094e0e12748c421032d127624e849b0b013a3e13385951d1534e606480cb011927f60458d3893f727f44fd816088db133c266840288d311a42364d5382e6354a746c4d109f93a2e0b9804f1aa7354c04d4e89886e3a226f0c5931bc13a2621c85149d0f16642a34e858866163404285f5997e17d44e74ca384d632ba5eccca317b13a0e26883829d03109c2c04e7f82fa07926bbcd770485138e1b484e306c939f623c861d1ce6076273dc4751c211886166857f88e2153a09ec2b30b161884173413b827a04ec2bf4e2b8c46187c30486111c56089a73cc5670ae2140273bc4bb0a9d39d625d89549ce7192c2fc432f865e0c42729c40507e2112c66b843a9b93164c7294daf84ce093c41e48f3912623cc15789109b4f164c2c4892c914f251c4a783bb114d333626a8ccc9b3b16346d74b4589aa2d126b2c4791ac9357e28c8d5e948713745214a1b8856286a34cc5210d310b161628dc88b570bfc2d54347879a0d1a67ecda91b4d33c672a8cf09493367452445a38b4630ba61ac1a703362eaa340c681060d2e265c4819f18692e7e5cf819f18b111fe67e8c968837106c23f4b9998a2067c5cc4e63807a398a1d8c153076139c662d819f1741317e5c8819f188d2c7658e819f16bd2e965d2819f18bd29ee53d81a9033a2eba737c8e104aa2152736cb81033a2a6a63ec44718fa1a3a72ece5d124d34fe2c98d3f091135166a28e5e9787110c2228bc29cd739ac0d2819b14fd39ae555819d171939a6565819f14f12b467348bb1033a2b42734c1a9033e29fa733c42308fd38466aa8d459a8a396a567c05d1c2129ee53d819f159d39860ce8ae4971f06940ce8b8e9553295c0cf8a5c94fb399455481a7033629f2554ce61155139960d281a9033a2e2a731c425032939860cf8a729c9f18b4643833095132a240cf8a6e9c97392c55d819f14e9392e0ce81a917392e1e552819d170d24f62c9893c907706a40ce8b6e84a7094c41d4d2d9c9e34b26cec5931c95237e12c88de9a5b3674696486f82ee05bc384484790de211c135883c9cbf16541754e5d922a0e2c42a4e5b8b2a12226b8c5931ae132d60bb859707ba32d46a84e5981ce2cfa72ac3010649393e6ce816f02d2208a05dc0bb06cd38ee0db810905820a7a35bc50b01f60eec1d142879b761adc143484790de23ba34ac409038d184e15a88008aff184c4cf457d8afe15f422981bf108e017c0b0461985a6131c12681ed0d2a183c30c8e39933e38ae0a082849c531a94505489d856e2002433c2cd0ae615ac43342b5856a1f4c15787f08c27184c30347d185560ab444e42b585520ad43e84869818a21a2711c3b7112d388659f820d17a938360bb83dc88db11b42014e0b8592393a3f7c7ef0ffe09943df47ef84ba097c3e547ed8fde382c13582590fd91fbe3ff87cb04a21fba6fac2b305621f62464c3891191360e1c6838b118d250e0588362927f1abc337836490eb0534120484b945a212a434c1ed0c2d211e0308d82811302242d0481f9286207c4348874903f0e341c5893e8bab0e1c43688470baa207a434c38710d137a625081fe9b5f163c2c8892492430ee449048f1907e094c42b48e391e2238a6cec17702d6) (ReplayFast.packedGroup 6 0x11742ebc07d03a1174e132872f04aa1bb22aec6ed02ca0994397860d0e621b54434426585960994137855d023a0fbc20084c105da0fbc0be83f7087639c22aec6ed030205f434d873504ca09bc3a0838b0596005c00782c90d9601440278ab684cb06040be86e5047a08ec2b4814d05ee15743768741023a100400f801707de05f40078529058e1304066805106a609945c78b4d1c5a2b4a2aec2c90e8913a630687310e82001c3a281ed05960604219835305922fa2165c6ed0e7a1b2c1658245023a06040be816d009e1574397869b04de1cd43a084c501a60e2c2c684e88abb18343988017001e0144365804f059604740c0817d044207b413b8a9914e213e40cf8a948597183439882ab055a1c643c18744849705b402780ec823b086c30687310302005c007811d0e32092c3a284b10e821b2c165826f0e5e1bb402881ed009e0b1c54642cb823a1c642568181058e2c32125c11d0e320b2c0c0801702fa003c1078b73033a0144546411d8dda04743a0810f003e003c13280c5019a092c0c082ed0ca5092e0c0820f1665047633a86010e8a1ce408e83b90e6e089e28c8e0a823b1ce40b5860d0e6203e408e85d30c22175c304860d0e6203e4087801f001e1bb4066824b048a09bc39780d103da15741134601821e007c00786e10dda0334087860d0e62092c1768600849706040be86e50e5e092c0f680c516651b8625887408dab0ef439c460d830205fc16a87190c1a19d606286ec8c1b06040bf82d50576347414c814b02aa056430687450e320adc1fa873707762d5a306c2d9001e3232303cba1033a2afa300c181003e003c066865287eb04341fa45fd88f607922aac5911aa5152e21984ce8a27004425d85711d122552267c17708ea0c12078c38901e11326267842c88f3165c6a943ff83820a821fdc71d0ec20ee43af416982d605a40b387fa87eb06040bf852505410fb64ba82e2860b16546a342239506088c53743038b3a0b1c4a543018ae2152a173c4c91bf10b5615e86d881e3034c07841f58bfa07d209ec175196d00861768e4a803303fc67f401180320084008830506ca02fc066813d0df61e1c09e86fb06020c146ec83ff004207fc1b182c5095a0b541228783048d0b561738301060a04f41bf855506061bfc2b883ad019e130c37d8dd905aa1c443ab87a70ed205c408181ed044e183430389d50c021d0c4ae82a50ef10b561738301060a04f41bf855506061bfc1e68571075a033c2618dd9071a163c37987070dee0b5428981ed133e181c30486010cea257423c82a50ef21bba173c301060a04f41bf85550ad2033c2b886fb1bb20084008870b0f5a1d3c12c836306ca12b405f8c7105ce1ec406682c50ec607b44cf86070c022574151854d039a31ba173c305027a1bec1b183ff07da14a4260413d827a1e6c3b9873b060a0d8c3c7830506c60d9425d80bf0e161ec4069816f05ce097431185cd01da012c72a842f0dc21eac72886fe827b0c141b184ad027a0e243c587730976284438b87330ea61b5412d8e46827b0c141b184ad07fe0fb41fd83f50e020e343ce8773097628443d08799076e04f43c7c6d50ea705e4163859d06021d4a3c5c38710e11bfe3c7878b0dfd21c61c487108caf195c183473b8e761eb23d1c58b1aa51d9e1598cb28ea70bdc27c8d0f06491cfe0438d488e770e2c38547338e0e0e243d1413d87fe0fb41fd83f50e021e643d0850b02791cae02d8447060e386c316470f82b2160219fcd29067d1b96269823c8db3042414c46c7990a3a8a2adc5b5190e384a00ccd0f003115660d4819d17550f9664f89bc87433274183401986020c941d086e50ab21de436a873f07ca00642ce855b0e1e013c53c81850ea609bc269887505ed156e16382c905761d9c395455987421eac2cb8e0d0ce618a465782670e1d0e863638303060a1b8436c87330ab2156c2ca85870ef21ec439d80850e16365402788710b862b1c56285e301ee0e8452287a28e671b1c37087330dc21e3c0438e8f0e151cce1808325085e1de439d8477010a122c34885c51b2a1c2a36cc16d0e151b1e2c986d91bc20f740b886c68db3164c1808325085e19b4346848b08ea11dc33986290db21ccc0ba877903ce340c72f4a4d80ba111c7274a4586060c1474f4a3582ea0262515c17518f60f6a31ec6530c7928a62c6808708ea10cc69b47958466065a3c5c38d07121e5437d878a9447034c1c48d6e942b06a4730487186020c1406880d30e9e37643cd47b595a229ec29b8e4a8f0f0ffc1f6830509820d8a3c1c179059634123becc6d03c91de60f386d48ee700840088305019a0d923b3c7b50ece28b43d5476f95e62c42390c4751ae11bee26885548dab1dbc36a87730f0e1bec39087788ee71b5437d877d0ede11d4043877902ea164c04d85c50d22122c21987830976346a390c08702ea026c2e1866d10e236ec3b98a110e411bee36a804f0df528460858da8941705ac1dc8a4a89bb018c19c444b8892112c2c0447f8632137423f49ff842e084c62949d388de11ac20149cd89a637aa4dcc5790ad614122e4c59d0b91267642d82ad108923e615b88f88a93166c2a44983884e134418e4973825a32f2447c4d30485203e1808319164e100a3bbca15101d1c9e0db81e4874703ec1d1469d82d60ee41ed468982ea29b2242c6890909)) (q (ReplayFast.packedGroup 6 0x1d243d187588ceb1b340c0801f002e05fc00786f100a2013c33a8a851516083453280cd021e0f0c54e4133885e00740c280210e9a1b0c3a482c705760b2438d8133145a1d62361c01d03a60b840f44473830205f4007801700a229f41f786e508e51aae0e480208d13092413086f08ce305f40bf866590762a222f9c2ed04e117765b4819f1791175656f819f160916ce0ab870e8b2f06040be888e8a9709a42a5453d8a320eca09dc177027514ee2cb8da6811b00440e9801d0119145e2c785d4893305ac52543fb8776177216ac16b10e5040e15287d08043007401081d302060b540bc859b0a2d04ce00e87610d9e1d946448746804306040bf81031a3a008424c8133004206040bf81031a3a1d941558728826700840c0817f0206347400e867103a201a409989570d9e0aac36441338a7605fc09980210302040c68e801d1c16153c28c83fb09760aac3648e850e5914ee29d80210e3e06040bf81031a3a0aac3ad44998ec20aac392413385aa00840c0817f0206347409984990e8d04ce0c0801702fa003c34d813300a20d4c00b83f719e114ee0bf81030042060468e853b054a1c7229dc2b10043008429e853b05aa040c38d85b3003a1b343a885931ae61a74113874a8a7714f42d9818102fe040c68e801d0a761b3c3b285f30352322229dc18102fa199429d467188e2040a332c185003916ce0ba816b0d9114f6010874d003a06040bf81031a3a1d840be81850a7707b45b9402185aa005c007813300a20d4c010449985561c6a242c3bb1b790ff6437877502e21be2174cce7190a3a6a081c10305ab0074162c1d303d104ce0c0817d093104760a682f6820700740c0817d05d2040c37487b302ea164c6b98de10e26013c1c485f30f3e1a6c3ac41038d560ba416286e302061e941fa876503021c340278261055a2a3408e81ed0ea1040e0ba801d010a0f1c0c083ef02fa0fdc16a843b0e1a013c130810314e61b940c2875082071c341fb83ef0876007416b8181003e003c660826f14721d4405f80cd01a216cc09981030ec90b560c0817f00420ab415b876505aa1ca2162c6ab05d20b1433286dd090a0ff40104485876e142c00e84770b12060400f817f001e10bc36283fd02e2121422e81d100d201f436480cd01f6194c29d4485890a14f2332c2e90d560b14332817d07fa2e6a332c3bd0d92122603e8546858b007423b858902fa02140ba8d731b76378c24480690d86026422e85c50f6a1a441624489803a021423b817f03a2117424486910b8a365438286eb0a8f05e46c6449984de1b921fec18102fe0ab415b86cf05aa1b22174c7af05d206040bf82ad056e1d8416a872485d31b7c00b817d001e0ff4174805114e90ff6027870885d3007400b800f030a066c0ce874d00a204761f783f700422a6c137843a803b047400e82e903ce1dd2174c2e9003a1e3436f81730f5216546aa86270c4a171424c42e9803a047415186cb0ec20ba43ba82a9054e1ebc37b8724803b04740f383fd003a151c2cb8e0d0ce618a40c0817d195e19c412282670dca1bc22a3c01d0da21dac0ba877b0b26378433685c309331a346ab43fd803a0ba41fe8353003a05f40bb859707ba19cc3148c35195d11ce1fb843a87fb1b443b5877f0b1e1a24336868d1a821dea189c433091500860be802114f90076174801d0df61dec00ec01d06261b441fe876a862704740bb82a30d9606040be817f06261bcc03e86f703a211743768c6f18da099c1278d770de10c4e15186cb0dde1b3c37b82a90dd1007600e831305d21dac3bd83fd88ea164c0438017001e014437c8d950b7a171432386910692084424543738b2611d469a8d908627007436882e983ce047200ec5971aa232cc31386250b8a1a3437d801d00d2072403e82e90dae1b2423a83bd0772122c37486dd0866146433286e685d304740be82e9012e01fc02583131c9611cc162c42f0915007637d811d1aa2189434686270c96187c2cb81770a8e01fc189857908e615cc2458e11085e1174162808708661e4c00b801d07fa0fdc0078e7506861e5c19c86970e4626540288cf0858b1264217857308e615e42cb82e1078e00741fe86d7058a10cc36786e71cea0d0c37482cf064e0ce46ba8345132a0dcc36d45478df63544312868d0c4e192c37f86d71aba151c193845d06851bfe6a886250d1a189c2e2859702ee15746ab86fc8df7165c3c886e3010e157438642c5823a06041fa86cb0dba0a8c65983b9076e1b2416286e88def05f40bf886700fa1df237ac7750df20e243b846f38b261bcc1538723010e157437546f38b261d74043855d0de91bbe36886cf054e1b22376c6ed0dde0ab43c246ef9a8a0aa423a87968ddb1d743ad84751a891b865c6819f18751b660b98e5e8dab09a421983048d9706040bf8299053605542b983128d8f05f4358ca1515511aae00b800f00a119d60be860d95be067452c460182b607922e9c1731cf515761338e8a8a8f11d472d4539833e2c2a274c6c713790b2e62b820f17cd09960e58546826706040bf82c10db104760f484e902661d1416482650e5e0b2c08e860d0e6206040f68bea89d31cf4099874504ca1cbc25d84e88267174c132872f0596047430687310a1a157438c8179058e1cf42c386010a721ac435586030c2207b44ae8285017e03dc099460182fe) (q (ReplayFast.packedGroup 6 0xdc1974265804e033200fc36906c602c472b83e312e60d8c72b83e30aea15b400f826507fd0f8e1f18a17041227b21ffc57502b20bb4053c3ff059d007e1b18e570a3a029c1f583bf07a234841b488651a32137c247824502a2056409a8641144e0c1c31682ed0be607a40e58c8503a6076c00f89bd13ad19061f1820f13ba0c1c31986850652072c4f4462b87d6029a314ce1d06590e661cc83388b57014c01143bf877e16aa2fdc1e503d1103627c8c80877f15ec0ae840d06ca395c12183bf09f239041df84f9081a101c435863a8beb0db418545ef802a16e603e8cbc881b0efc1b084f9080e0c7c191840d136206744b5440d881a16e41b689b5033a25ba2dcc9b7033a25c2206c40d135e06744b4440d860e18b431c843b061610346fb895e877f16ac1df832306c6395c0e583e3138206744bc43e3841e086c4ed43bf8b560efc1f1831f145d0f8e1df85ab041e0d8c72b831f13bd0efe1f182fb06c6029c1a58e57091e0efc20c8640877f16e418383be8b7318b42f3820f0b72110c22285ef06e2270a1f1c2fb138229545138419060e18b4053848f0bce110c22283e28bdf0f441e789e11c8628c22dcc3d1079e27a47218a408b5726ec2cbc19f0621156e3ec87d5076e1f5a2aac1c103c9097e0bb8387098a097a28ec987041e25fa28ac36114660e5c51d433f9442278c51d833f14650aa60698dee814f029c1b441459bae206c154881c823b167408e814489ab002c35f4497804a365a242c48510c20e1c42e44858712218a223c4470ab60cb217fca4d060d036617f80d906fd11ce584820f15d511b6268850088d303ec24244238b26122a1fdc16707f5100e0ba80850b2611dc32686470bf6171c3438d4a880338146438c7e87fb10e421b806a87ef0d741b143f58ce618a465143ef82ea335217fc37d136613540ff404987ee108420f804900450a3e14782ce85c70b3409b4017884205f400b428188463a0212fc25f1c523612008c01113a5088e0088468844300446d141f5802214720f9c0111a7107b60088d8e830f004423641738022359a099c01113150416008810481e7004467b40f18022336a06ec0110a2902a60088c788113004406e40238022008a035c0110805007e2108a05045633044f4820f14a9005e0088c9308ae368a007c00f044203cc2f98020801f04cc00f802100d605f40e5818116fa03cc00b800f041e2ed427c805115a1007e0be8181004201ac09981c9003e2b74044820f15cd022601081c901e6005c00784f900a21b1a00fc133004203cc03585f30b2e0bb40e480f1011226340be81810d360084200801f02fe12ec167827d07ea0d7c0b98b17162a2c7c6fd80a9092e07d42f74173830205f40bf820d16ce16e408b8b78811303cc07884f9095a00842f98597019e05f40c0869b003e003c05f80cd06c212ec087802101e60bb41fe8245054605cc04482e30df21e1437a87750a5e37ba044c02101e6091403582a3002e003c31186270c06087c04480510ce1022600e82d702fa01641e185b91bfa26b45d181ef050216d417f8089029105ce035817d02fe2db41e18ba481e3008407982ed048a01ac151801d01e21be41fe82e30c3e332c4fe86fc81e3008407985f30b2e0bb40e4806b01e2061c0b980c5131a1c7a0c3c02105da05f40c085f30d361dc4122801f001e02fc06682cd0dea1dd43c2862b0a622eb2078c02101e617cc0be81810d36091403582a3003a05bc171861f199627f43c4806b004203cc2f9859701e205cc0628021054607240c3898d0e4905ce0c0817d147d03c600e806b00420a8c079824502de0b8c30f8ccb13fa188c2e680bf01e21e32099c021190203ce01081c9039601ac0c0817d02fe03cc1248b7116d22b7c5c681f3026503ce23980f300d60084200818107de05f43aa817305921d441a984c108662dec1078263187905ce00e86cd010a03cc3aa802100d60a8c0c0817d0e9209a40b982e30b222dc44c286230ac21a7c10784e703521552079c18102fa1b94344817d03021b940798021039219d2099c307170503ce01081c9039601ac0c0817d02fe03cc1248b7116d22b7c5c68e1903da16d2079c0f3026600840e5806b030205f40bf81a50b5629c41118e6b03e60c1c53b45ab834e04cc01081cb00d606040be817f06462dec5b78bb103e60c1c5d3413380420724035817d034a069c52b832315c903ce01081c9039601ac0c0817d02fe2dc45b48adf171a04cc07941f38c5a07b664281ed1bf504ce191832117162e145c1841105f60c1c3168c851c2a07cc6fd40f38042072c035817d171a05fc5b48445003a021453981a917060c2471285870be901ae010806b05da16ac0be818102661a6c3ba86d102ea00740428771048a1be437a804f01a635b407945ab804201ac176813302fa060434d824500420a8c00e83fd05c6189c2e285ab0d8a067433045ab803a16ac02786608b57008415186df0db6061e1c48cb4826700842f9806b803a061401084730d9a01ac0d0825b0e920b1c164871b0ea21d6423b874d077a3932035c473003a0614366802103961aac0be81331cca1b0c38d8167003a061c01082a3030205f40bf85d5033e01ac5e48bdd1876083c1068445187a2d2461083610612329c6158b890a5e0fec2d546c9833e2d22361c01d0d9a021401082c7059a) (ReplayFast.packedGroup 6 0x13dc35c4385891a0e12127c267049e210a271c10909c51cc62b8856709f91cbe70b829d06dd05661f981588e0f003c028870700d50fde1fb80108e5b0c6c68a80108e571cac10c820916711cae5f4820d16b116be34785af1c091ae6278844b04410aa61c482a8836b12ac0da46ab8b1a1aaa2bac16b0d7114862908574823b09bc08e42038952080a1b8c18306e1145e1c6851688ff16346a0444988fe26ca17ec2fd18f9106622484188e53086410d8b4c812302440b0471d9c7e390a378ca090de11c6e38d82b30e391c9612d826110a91c8e12d826110b51c7e11f8c9b01511c7615b88988e3722a4158892882e7326c0b9471985861c5e357836481d3211c0744713816e0582377c6ef10b516162c284b109cd040e08188f889c701840df40b586ca02d427144d989b20cba388c51503291c3e146844e8e1b286c53e470b8a320cba384c5730a9915662ac8e688e0f00f42644705834a066c53a47038dfe1c060d381a515751bfe60981a915351bce37981a703362e7237eca67033a2c6a37dc19b14ed1be66698a9c8a0f141c61746f7834a066c53c46f58306064c1b8c98906e11bce5c0819f18250a560a980670151080e14a80b704051bc616e80a90046058405b82428ddf095447346ed830a27f21c2c3851d2a01aa375c26104b6098c42c46e99706067c61046e785b60582372c4bb1d0d09e605482788a7314e457046e3828a20a236fc3b31011147e291851f07f91b764188d8311a907b6210851503d91aae2c78585129d0a86150851f0d551306203843d09811876418861d10bd12ce25983bd076e229236dc5790ad6140236bc41f1d291b460c384fc8d9f0ef471146cd8a4a2872365c43d1b7d1b1e28a81908cef19dc5a545998b320ffa362c371032d1b0e119832e81b304e406c46158d8624a226cc61509b201aa361c85b0712246a074c8e101d2249a35fc1710f7d1aae291806a8d13136c26b806a82a3201c0a8467983a6007423e847b0442294222ac455065d19de1068bde84b313c427b832e81d70f8442040e984b22152072c0e901d6039233ac4290f2903a653380e9156d03960728b548ce72a6c72c8c0e83db065c0f680a902c119c62b8856709fd06360c680228827104c5c94661982e087459f464f830e03c2099ccd90265190667c8e18817b05540ad80bc8c5707d419c409d91c623c404e4251921e094447545ab84420c422cbc3e103fd0ce622a83388b0314dc23243b383ea0eca14bc297037d15ee35785571c850fd61fa8a028aeb0d64750456d85121aba28ec08d03c91456022804102c1022604480cb131912960308160893b05e408482bd025d125e0b081ed066d119e26885048007000c24b40178006005a140c0030501112e001844a844b000c112438580060e12227c0030e0511360018e92887b000c24e44198006394a1ffc0031d2d0f8e00189a287c3000c25243d18006373205ac00301690f3e0018d988737000c63a4371800634221a8c00319ad03c600180f0867f000c649433780063232055c00301550cbe001858082c3000c0b04311830e1402103c003024232320dac3f30946358c1214181807a35820afc4190bcd03ee07d8a0a82bb076c0e8415987d610ea0a8c7c70f860e1c3e5401f80123692001c01f000500de6918196803f00dc00f8597065d007e01b8311034e007c503839b041e276201bc31f040e05440af801f02ba0f442bd83cf006e0604721836318e2090401e8158830305440af801f02ba15ec19b4159834a25aa01bc15114320564103815f006e007c0ae83d10af60f3c19f89df0302390c1b18c710cde1284120827d060e108431681a500d632140ca896b134210f40e98027139616ac0da433f82a2057c00f815d0af607ac19b4159840e05440af801f02ba15ec00a80af02b20cde11f819b034a26c4685896a840f05440af83d1079e138c1b280151cae05644cb820713bd05661e883fe82a305640a88e5702be0cdc10a898e866f08140af415982a20d8422683f30af6007c2b6415182be00dc00f815d0af60f3c1b28363033605444db8a2102fa1084183862d190e056419b806b067212840098948866f05f419b8205034a278c4b880af007a009c011415986c60d9419f8a330a2a19bc70289d10512084c5074151806e0d941b1815f0336007c1a8817d084205742bd83e1047e1284035866f04fa0c8c0a88371067a0cec0d2896912ee2584653895a82a309f40a88159079e0f8c03c80290686113c233880901d625a44b689610e56256a1f1c15d003e15ec11f80af02a236d406643e186ca0d8c0af819b06a231c468583e1034a25ba1f0c3e1034a25a21f0c3070c5a193c33b81a512c50d4600f815d0af609044da89af18e20c1c33c89a682bf007c0af815d02a205644fd851d06a227641f089ab07c60efc4fb43e3803e0f8c1b0844d07e615ec2b6c56d0a0200dc21d43e1803e0d444ec815d0af614741f189f102b2057c0a889fb006e15b4183862d0c9e19dc4fb83610a0234621a8c51d07c6007c4f8815902be05740a889fb07a20f3c721836313ee19bc1b6827d060e18b431c864f0646259c019831707c20d441cb89f506e20cf419d89c71302329c502451d803e0c7c4f943ff883e0c721f1c01f13220d9472b820d13b10efe1b685f51c1e26fa01bc4070c55007e1df801f0306))))) (q (q (q (ReplayFast.packedGroup 6 0x157431181470e65112623a84771055041e0ef824280cf041c033444797260db45cb44198252048c1cd43f7845e0a3419742db85b607ea147c2cf05b60584147832e875f0d8c1bd835e870f2b0c1078a8e80ef1b741c3807710690e1e36e8d8311910dee4a183688023037c0088c9686cf11d4401429986f6004203bc387071a20b2039c07300ee008a056c029197a177c0568298812314541188090865b013c41840119a2a0d6c008429b82720d9a140cce91b7d082e105821b15a606745d9420b843606a47174203933a0a94159884c83af0ab4152861482670a6c0544103833e2982054c6191122040a03fc1d70396008403f82d905ea079c05484f908320ff41b18133089902a60eb81cb00fe09bc17a8281015200840e281cd08de11ac19d86d10416080c725420b98e204e41b242038efa0d843588a7b02360cb203fc28103ae11c405481cb004207140e6845d03d211bc235833b05be01fc27c84fb086e0ff418f836307ee123c5a284ab089a13240f1827109be35dc63787730406082c57684a9060e18dc2dd844709960ef41dd8947123a24d42e9880a80ff19e40f2807f02aa056c63682710042061c1228449048615ec1b283af017e392c38d876b0a761ac453d811b10120aa42ae88948503075c14081e704de06460c88d011a450a060c1898903ae02a40e5802103d20784237846b030e0a0419284f909f61d141b1428198e6203c690420b8c5618620ebc47105020cec6938369017e0d8c058847102b231a420e86bd07d2101421780a9038a072c0e6845d048a09ec13b81e708920d7c2bd83951c7e151c12180cf09361dcc10586dd103e0544183808508ee121c316868b0d221a1c64385cd0c96332c125861d1c0a075a24dc3ab0ee6121428b881f02a2377434585cd04961da4425882687571aac2c4859312a50a0605481cb064a09ec0f382f505b211c401083ab050215cc365428185b20a04303849b00210eae054832504f6079c50d81cb004207141b183690162128c253801106320d7c71f83ab19320962251c1e705ea0b640e580210502181c25180108c0f112c733832e8997181c2658b91033a2aba24bc71d0d5d063e010813718de31b40658de5031e125a180c5690601096612c8e4a841712a4165820b0c75132e26583068c772a3c0ce8b7489b329dc0cf8ac089532f8c1078c4886e312a46e542dd822a2c3a12cc20904362a640d48c048447096415982a5120506d62b48222833306640da422990621dc4114883c85972b0c0ce8ba8844715c42bc84d884071dd416541b583261b1c1018370815306d43bf82dd039600840e6808d00da135417982f503ce09bc3568409004e099465480a919f600e41a68de50de215e426b82230d95102620484710c7506d63bf82dd03960084046806d09aa0bcc0f3832113660da40138265079e02a408581b506c51e1e625819f17251dfe0e581cd011a09dc03682f305ea079c6f9832106461dfc132810f19f636c40e58021038a0734237846b06761b441b0832d0f0e31145c88c4117c60efc6214787860e18dc2dd8539088f37f4037805b179d0cb6104832d15de2fb45f78bf1088e2ee2196c3070c6e16ec196819f15ea37f45de432d96f22ddc1968adc8f0b08245788bbb17ee2ff42238bfa8eff0c8c04681e71be601b40e583691bd21df63be872b0efe08340cf8b728eff067c58d477d84321cac104877b833e2c5a315c2b7055618aa3bcc367027218f23bac21b0412300a3b9c77304360824600477398a6083c5f2477191de235440889ce876b07d41da44a590020ef43e9405f80be12922e8c0af089d104e20884128a6b174461f8535186d149e14985268ed737d444e87d2852b1114712414f82b60a52098c14f03e604c20b5c17502d61eda3b4c86d10f20e1c43f4765984206a454e4763897212fc03546e397ae083c6124145828a1b8c42d82a710991bbe5b4819d1509093e12786ee8a4f115c29340b3816607fa3a5c9ff0e951d5e52c81a916091bde37b8b868d131a2412045078a0e069c3ab44db9486056c02184db0481195e344823c8723195c1c84761880e10ea3afc3fd0ebb114c22b833e8eb726cc3a74759809e05b4514438b92a20e2c4a04757834a2b2a3aac349010e35e23a9c57b06c51d4628a8d608b5b358400a85ac8e9f31cc5128e828e9b0eec40540b7816e0a7a3a5cc0f043630ca3a4c0b304011ab61198e631ac60cbc1f887410a3614fc6c4462b909a240c1c489008993147c14d408d811a0b74138408d811a09ea246c20d17c5023619084d5001e0c8c0f486790d5a12dc25e86b904e202342648025091a18ac1a146ad864607a4036873104e2134c1b48ca904ca282471d86ad06c51d0e27b843d0e851c1e49683b7123d1b3636681c10539096647a82ad12510236028803d00da023427c800f01e609640f284570e0d1d1e51b8b128e8b13f422683fc8e87149c12c412b90a20e1c42c4125825604940b0474187ce3492389c20119b2113a059c0b30e251cf616381368e772d241068bdc8993062c26443398a320ce41a146e79bd2128405b80b30dce07f239cc26104b6092441c41b5836a0d7a385c59b0e15115666c843c88a3114422a4737858e151a320c4450c811b161ff86c481ab035445b4735909e0e2448340bb815e02ea399c5cd04951ae64d28258891b) (ReplayFast.packedGroup 6 0x163418940dd83de00c2050c06b01ba112c2a6402f80b20be4222811302220c2471283070202161c3168093190a26f423b848b0d220524050802f006115de1158de881d7387c075431b88a616da117c9a90b55055e0aa8156827f15e41174041808204fa15fc2bf0c0904ee09d831a853315dc14c453f8b5a34020a7cc9b029d0ce629f83388c2701f439b456f8ade373a28ac7051cd9045628a84c9160604545a3460981361b042114607897a10e4281430182ea35ac180460199da26e422d45fb860e18dc2e588a1000a031a2f7c397080117b60ed84b38022074223cc4fb1a310efe102818086ff12cc45342df877a1d3211dcd210479051622285370611049e68c83e90cad04866078bd5170230341df8c0a8007051400881d1024e0484001832312f505160e18c6f1a2e13542f781c5028a08ec3378223836e07a20e2c1c3057a079c0df414583d231c40e181c50646345c1908c6f059a0084087804b05be06dc0ee834306de0d844c9837f0ae2159c6768145048e073c2f68151103e175437483cb0de61b8421988a1044614dc02a8479125d17be0e181c508b20d0a29ac535182e30442988c148bdb2f741048c128ba7069c37445b783ba106a2d9caad041e2a2a117c569045e09aa2bec1ab03a1136e67689b90d8906d60da837c830306045bf819d033e2a641918c048303136c0c08011180e15f457c81c917d6076c5df844503a618b43188c850cfe06bc15680fc8afb15f40c0c181180a16cc0d38be08b67060460281a9153200f403f8c0712762be42d981c1195218f22d9c45d00d207442a381a915310f4614285f70d4106060c08af91ac207242f7863c8303060454c85b307a206945f045b38b6e301c2bec5b30be218d426dc30717e90f461e882ed03d10f462db806903a207a46b080410842136c64789eb05e60bd43a880610afa0f4400f863c8b67074c0ed85b28b6f069403f8be08b6726f45df45ab803e00e40048157024e0e6a157c0590bda16dc33f8dfb00de0abc07e438186c20e02166c07d0c4211c4166813706c22724275c34306de07421d4ca03071a13aa180c099146a0c6a024c07d00910b8e0e185fa80930b340248405080e153a024c2cd00920b6625d854f060201fc6f5404985c60b3406480cb18de31b421d8d1902b2004420e81d107520b643c181e903720c8c02442d984f609dc0bc82d88b2f1644273409181221b1a2c1cdfd0d0603f22bdcba1041e2dca1e5cb89034e0f2a24fc77710290f3e1f583e712650b661e8849e825f054c0bc82d90a8e0f3c001812e879f054c0bc82d9079d15be33681471a9111fe2c98d4308fd15ae137808c8abb326c11e8549894201aa2a3c2ed011906ce22281b28a8b1b6c5b2452b84c23752293c56b0e11136e1198192895331cc36381531d05129e6b28e731145127e3a4824287c30f84293832e8817102c368446f8d36379418e4297834e0694560406180c216cc22b829688d7016c74c404782fa011c011445584fa19ba216c1e10d850ea62b78d9a8733082410d8a988173066c5d340638172018c1d4839887970f2c5c4440998ca083c5ff43cb83362eba19dc92111350a06240852a827704ec140431b82760c6c0b687fa853b3294117829c863704ec140885485b71fe43fd83b710010a9e3678d3c81b326cc06c40bb817609aa140c1750d7d09ae16d859684a7094c4274229959a083c54941e3878e0f2c1e689308023072c00841d7982208245ed418d9046374c4134145865e10b40fa401180fe0042099c1a916b102f60a2804f054d019e6d78e6e802302f4008840908e202f40088d2700ce079c6df869509521d040c986f3093e071416c81cd08ba0cec22a8583094e12a46378ccd0f0a01dc40f8151010a37c4732868b0d221a1c30485c51996026c6ca8175045102f6033846f08d6003c2ce80b3830e141421b85aa80cf11c40e681c501660044375869500ce04dc1358e2080cf00446df849f05021a5469381e905be0cec2cf86cb03c2078c379826b0192032c033831b0406088c3c281d7071a0e2447f40b783ca02f428e40b38a8e003c237846b030e07a423881cd038a12dc11083fd01e633b40c6813702f602cc0f2842d02aa136c14f8739016e1512059c2df03be062c39c80b3026638820c6c00f067606346988325085607940aa84db053e1ce405486fe831b03240658c6d00ce063428e4547801e11ac28183fd06c612ac586454581523882135c2810151094615a85e11619081e135825082af055c103451780fa1cf214cc56705310af615e8d80870b0b64385435b857e15220f6c17d03d9081e0a58206853315cc38740118022079c03f836306d207142ae824d06b61512008c1c5001e07a403f82df06c60da4237846b08e2167c2a3855d0012009c008829906b60e1412b85168abb2c34255871d0bc1151e1a0833b06d20dec1b180cd18da31bc033872d0af62c322a2c2b510822c3228bc0f30c0109ae13588de8a2b132408d811915b106c602c8dfd19de06c226bc00b0a89132e06580c9004502de0ff80b703f9132659f8c11022e2bea11fc07b0055053e0a7823e82d705c40b544a987e6135c66842b5856a1ca433044a7803e34c40cac19514f9128e3868324893706dc2f042b5842a084c10b8b5c854f184c15a87f3054e1f62021c0431a420792243c59505d6)) (q (ReplayFast.packedGroup 6 0x1aa0bec217157d055e1b08ab480d710842038021094201ac3b0833f0a4619bc06f414f8842101c01084a100d609142bc80f308a616dc29f80091afa07440ab80df842a04ca061c1a50e061af42028021042e2afc27784f5089602ca02dc5690ae215e46e5844e808b01140e18bc5039a30c422281c90185011606f805b0382303c0228aa5029e34442d1414f808a2a9401380ff843200c206fc04506462a9202dc045154a016c1918c2e80b72f1402d8011186211147128c1c80b72c045e28059002230c40e884810546067c2188c1d05f20c1c450862d0c6e321470a85bb1bf626f40f8850f1c321a842fb8284808b011402d8c31038607245e284450187307460783090a6e30b202dc1cd008b0044618804b183a1bdc0ce8b01060e18c433f86370b7618b431c8c8501be30bc4fc831f184e00cc02d80c3062a0f7c20b84150612118432185870d0e150c2a0852d1bf6011460740c3985210840e78e7d137a2f1422c80651a260dbc0ed8cbb037d016e64382f90886016c71a8cb10aa238cc70183310b42025423a8643056e030c07f83bb0bb61a4206fc42f0096141a022c1c11789001e00383c2805710840228197046a08e406b8d61191e05f40ed81e101be101c68c801109ea06d4191802b0b720d0a015c031041a08645ea81c90056053a06fcc8f084201140cb823506d2345c06b8b0d12e605f40a98d6101be076c0f085b3161a2f640f381cb03c610bc21389cd103e0544017804f1ca2121442f4427814e0b3c2b386cd0899078e37183070c6219fc08784cb00a6078c4508747161216a457443d1824604a40b04275848e09d401843718b22162c4a941ff83f60dc40ff428d865e0a3422743c7943629ea1dfc217077d0f063fd87bf071a1ffa098c155026107be0ba8608828b06a461e4031806200445a54031878229940a2845d001e06a40ce836916922c6420380311a322cfc0e8861903dd0f060a28ad9168e00441908323092e2d2c5a08b4316920c1c0c182f9082218b431b86330c6232142dd86630cfe0f045958cad13ca329c1e18e15137a3864240850f01f207c41e843c1828a2d2c5a381c1167e045429b83c1072a16aa0a2cb47168207345a581c903862cfc0a28b2a83df06741048b1906d22ccc2108548813f0784731403186d22d0417c81c90382072c56c8b2b1696016418381010c5a013464280311bf6027c13e81ef069a2cca18ec3c70e8106d627784510369011e01480ab008d08ee650831d084e08ea2b1ca47084511361b1844d075d13fe27f867109a61bd22adc54119e50b7e2ad82df101a0ee440941418766391207ac1750b1e013c1c6826d1492373c07a8563028e05046e145b1993a03f22b2c4f904f504ae161866f0e3103ce0e9801d01e500be72e812b07120e3448c4007800e00ba140c0070501150e0038c8a8a83001c6ba44bf800e178a0a4c007029112f600385b0879b001c2b243c9800e17a21e3c5430a820cba0f1cc39041e2f6a0dac407087a01aa003c3c9078e0f3449a81e3000e0d641b240078d2a0d840f18c97079a0f241e388e9126a1e346f6852111f612f40da83c7079a1a541b081e3079224d46f688fb0a421e3464b88e9063208843b18006897b1a541e683c7097a12fc003c937000e24e234dcc951c051a561e683c9078e24d450681e28d170b1c0f4468384c21c543914379861e0de2330cc6b03c20d4232bc6d919c60d22329c20d03010a1607c82848c6b25f40d48a388bab031409945d38c6a175205cc6e90ba602e2327c19b034e2ec231ac19b034e2b92050c9a9014110664d48418812326a404841b5935206d226dc9a909b512a64d484a8885b26a421643f793520fda315c9a90e21063e4d4818e8c4326a43a1461d93521d2230cc9a90eb917464d48712824b26a4092445193521142260c9a90e8902d64d480b4893726a426041ed935207b223cc9a90c9d005e4d48016889726a4225444f9352113a226c9a9089910f64d4843c87c726a41f1439b93520e6a1a8c9a906a103c64d480f0867f26a419f433793520cda055c9a901550cbe4d4832e82c326a40b042338466076c03043b19b820d641d8417f935205fc3af441b840a085459c43e1842a2d7a02fc9a900be06fa14ec1c108360c6c4d484fb06a2174428d89a9015e04fc07585d1053a0f8220dc9a9015e04fc24d847902b20fa42f0829308360cba302ca5f033a2b9a24dc2f502b2126c0f445fb85e609ea23cc9a9036e07742e841f789a23702006c00d03ee1c7a1fdc1170bf504ce5a7847916b204cc533860500222d6c30c83f1060e18b431b8631034e321c2dd867f167e18740ed84d5038606fc6f98adb04561b3432983fb06de2d4a1fdc4431962154471a805b09060cc41fd806e8c3b04cc5338605127612ca30cc47916b218645a884110266299c3028d6303a6076c596801116b6111423c8b590266299c302803d05f20c1c31681a7190a385459f81af1c6207c459a461982660c845334605963611e40cf8b5888f304cc1918a66826704cc02581a50dfa2cfc2108cc1084218f41158e3d032600541e781e108f209aa2dbc1e11ac1094e0bc8270840f081c12988608b5b381c3a844978d922c6216ec0d9092d046616e8119022e2c2a16ec2dd18a916ae1b7834284ff09fc174415f85f6057a2a6c31906490c4e23b81d88223) (q (ReplayFast.packedGroup 6 0xd0c22883630042135c26083fd06ba279a021c4390b3a0bdc0a58017004211b473c86db0a020c441b1844d07c613341998140802f005c18f80b3080e010c5a28d2f01420c8c03b8d191486091c01a8099002212b42938d8b06fa0e0c1b0815b04ea039c171809c8167026400b815100ee00bc05980430646101c68c80a1016e09740278034816f00bc0c682b10a2902ce008804300ee005c024807d03a2167c18d849a813b045409b8825103a209c2ca8d2d04d1010e03b8407002e3464050842f0022010c52180b3013a0112059c0a1080e005c68c80431486004403b84ad085e04ec04e80b3016e249447682bf129902de09d80b701ae0d9c18240d7816e0c14728856101ae24da05bc90b10aa249c4708d9d068228046ed40b3885e005c03b80110142101c68c80431486027415184ad01ca32cc1e080b310ee02da072c42f002e01dc00880a1080e34640218a43013a04ec25680e50166127c07483f5057e20fa074c01701420c8c01a804f10f50396217801700ee004405084071a32010c521809d027612b407283c1099e0c142b080d7100903960e483d301420c8c217801700ee00442038d190086290c04e8035027612b41a1832707f602dc182856101ae013c43040b7909e0ea4487409d81d202743f68593040e02d604383731a9e0dd2059c857013a24ac1d489248087005c03b80b3080e071c02140b3854601dc00b80a1095a10bc022802f103e165472486230c4a1a7c346848b0ac211d427380b480ef01dc0594099802e028419184071a321bda03bc017080e10ec20e801107d22d940f3800f1a3202842cd82c9070a0f8c6828163029a1b5c344807700ea13aa03bc0170646101c68c80a1085e0ce403486f7103e01dc0a88477010a063c04c40b3802e349a021c0170142101c0938246803b06e428e4017803a039400b80430241005e00b804384c2039200bc0a1001e13d405984f5008602840bf82f70296005c18184ef080e10bc1f88451037a37ac00786df016d039605084f5008605fc17b814b0606003c00e84ef080e12ec05981bd1bfe03940188d3106c200d411c81d71012013c16f40e58142010c007830302fe13d417b814b086e12ec05984ef08a2086405f80a11822028420383b310120c8c072417f83960724050800f09de13d4059845106850486124883c816f05ac05b882510fa28b442440b7889224f2021c01703d1007605084ef002e10dc6688c9b09420ff40f484ef0142334425084f5003a09040a6815b05ee0aec30e401d89de13d4050853f05760bdc0a581bc802f010c00b80a109de00240f3843703a6007403d807d00ea05cc011804102f6089200bc043016e005c00884a102fe074200bc0a1002213bc11e81e1002e074205bc043039210dc0e5834303a6007427784f50142101c0da845103c21572021c1d3003a0284021851f016d010e1918042816f115c19f4043880e074c00e843709ea010c0f080171d221d3c19f843d002a07d41af8e91086e28940208365003e105c03e84b2808702840f3840709de074c00e843704ee13d40e7822108ae1ce46ff85fd08a200d40ad82eb0086080c05b81f301520b3c09040b7847e02da101c04500220d8401880e704060d0c0e48e6c85d70c7c74142bf898e035a13bc4b501e603c202fc34308b2017c6f685aa831f16f42e28ccb0d220444211877081af165c3528e26816b121449b40a18aca13e4693840d0042063c27c807f080e12e42cd85271b16338415f80a1070a24fc20f842104ee090c4d9814d02b6035c05a84d7197a0ce20c7c40d0aca13e4203843b02f213e413b82eb1a560d3403e818e868311d41a043fb810e0dd623a8cc51ab90c06043830086831634245430b87862a1201ac03503e300445554035808a2a74553834114b22594203845d060e0d0c3168637064e321431c85bb063e2a7c00784551a3229cc2fa803506162a8c1b5837506c200c408b86a307f6207c450808702da11d40f84455886e13d40da831b1986197c542434186820cf45558aa7154207240e18a9b150a086429b827f05d200c422a8a8a896f070c5424497979a083c5db44878aa6157c245448183d20bb40e8447d85e605ea06ec04d01b911ce15b85d488e311c425d8cb8830f16740c344698b3a0c420f7c08708ea07ba175c17905d5115e23d86db08fa08821cdc471059239da009c011073500260048013031205ca229c09b0b8612fa225c4750b2636e220cc02700a2106400f44278646319c213819f1769109e68b836881cb0394339441787a2007a202c1a7034a29721e7c2ed0a710bae03e8cfa830f061c282426984d210cc36a82eb0ac23a921ddc2ed09110ed617a808c8737144c3724267963a086462f417782ee05d43ff416f84ce05ba1b8c2b708d103d621980f486a716541b841c78256071a006c01b0019049e1a9812682df05bc243428d877e1b8a135c64f0dc102ce30380b2846f09ac11b828c86df00c40d3819b16450d461df8472866305e42cd81e70d250a161cd8050850312b42c3842f0502130c27e423987e211441da42358062086460a41f180ae0d1a0a4c05700aa05220f1c45308ae0d420e7c4b702fd07360db81d0837f134c0b9419780fe1bca0bec133042a13220a7c133042a3882061c3cf1a3101ae122870501861c140d282450e0605f41028a8d029e) (ReplayFast.packedGroup 6 0x86460a862d190a070410e8bcb0332026402c818304fa0aec16281ac8003012c0068027006208640008005043a0c8c582803b187a1cec0e08bc903e2329a002c001004e00c410c81c90076005c15a40018642012c00683070c5e169400080230c6219fc656802700620864022821d08ca118402a83df087e110421a84e109ca00144f781c11389001600283c9022e31da000c04b086610c419080230096003418380270062086431986590c5a18e4022805500a2031c000805700ca070400e40c78382302a032c04b001a009c0188219008a15b40be89ef0009000667a836d018a0c5c00088a080af07046064051809600340138031060e18c43168c850c6e16ec10e8051008a27140028117178d01560138031009600341068307043a067c10c862d0c72321457f8afb16122bac0e084a115d201b4100827d19ce0192002c3070c6e16ec2e5804b114201c4002805700aa031c07180e108a5014633f8445194e32b470483c3055e38642318483022606bc08a40278022009c028803f09aa345c0228d310832000c2bf8b0d0a6a0d8c09c80d9037e00ca0fec45109b9078e0f183e8812b0c1c318867f0c6e16ec3168c85061a1a046fd8dfd01fa025430b41f7816e07a200ac22b002906c601882190e0506be04280810ca106061048180823715ac3a040838106026a023c1df008d02c611d8c7280cb11140d781b31cfa046a011c1c9006a070c49d833d00460034008830704d60f2c3798631178619fc641400d801a008e1918034801b00d40088c23001a008c57e80650062045c60f406583ee00d2011c1c303922f04604833d1832307c10c8537006217bc13f82e90802306c5eb827d072a02c470084ab1276290c1af400d806a003457e893b0171003601a80111846307c0d881c1181214dc00686291831003603280b9007a076c6b18df31c2e10a400682190046009c01841b180d2307c0088c23178207442228583036214a429881d3184a02e40f4803d1ac60bc426d874083ef345c05c41f184fa060e036834c8237000433d4035953a07c40fb80350236060c09341f7954e07240358537028212da08ac50d0b7d00d608a8aad006a046c53e4115843a2a1454e8a59061a01641838ca7022a0404316863101f2321415789bd010a176208dca59023607da0c1c1c1043601aa08dc183153a0c1c3168637190a16ec30d81fd150a076c0e081e900d60b8410d820904322ab45458031015e0d3413e811b057214dc553411b82362a9a0fec9bd1c3237f4042831302ce17920fbca9d052a2a140e0806b03ee160455341f787422a720fac5ad02e507ce04f823683b304cc698806a83af06a45d341cf886600ea07fc0b3064e03fc1a141c7864e06f603e8342837309743534125824a0d0a0dac32d0fc900d605080348333109c56a416582ca28f20cbc1e1046d062e0c581e8827b04f46f0401583f607f400a8e368223098c21981110ac2161207dc209166d003e00780fa830f003c0c3418f801e11a2009c00f00250636007840a8263003c0984073801e01ca0c2c00f054105fe007827882c7003c28f415f801e11e2044c00f0111055e00783fc82a3003c110414f801e07ca0a5c00f19f903c600780f08047003c011405f80be01aa093ca7d002e2e3c0938aac8133026433b40ab815616e2035caaf029e1c0c03f8abd1c9601ac52d814b150e3a740ed8ab103d2035c546820f041a2afc0998ab7078a055a035c06b029e392c0e18a8702a204cc1068a8d199e0b741b2415180fe2af4222833d15662ae455782ff06120e5c2988ab506c22afa0a7c06b029e0c7c0508abf041e2a3419e80d90ea5053e0a7806b80d62a6a0a7c017157e01fc10781d1151a0a741b4402980fa00a42ef414b80d211742be4119987e083c5ef40dd809e03362b78a028117124424a83c8803300642da405f835200ee62a80cd026600ec725808b17a23a7402f80dd18b5017e02f8c130076392c0458bd103b6083c5f480d703d103766258c4700be304c0528c5117d20f141b08c4e811700ec06681330116017c609807f18b2311c7258abb05f201641868c5b014a2fa41838101194e0374316403b819a00ec09940cd8116311c0348a1302320c1c31b85cb0b762284351800500ae0154063816d009e026c2de8c5101c212f2045cb0b067a311c0e18c5517a2017c609807f18b2313450983070c5a18c4643867f159e38141cf839d190a017422188210aa206cc34784750a5e022c32185430d221a1c3258ccb0c2235940ec8de70926057a02fc0df0e0200ee013803b18b6345c02886f3002a02341da81e7041e03341178be9057a174201dc0271a2e01443798197002a00ec04685b906c20bcc0f3805f03a105062d8830681ff01a451540fb821607dc67e814d00f100760a7821301fd006e15b80fa8017006c005801c824f066c5404105801e0412090c22d0dcd045654e830b14b103a60c281d481cb1cd448540338ed225141c540198886104417d85e700660bec64385a1069e006474c40d784560bcc17a8198816f0bb401040b38d6a36dc699409d8e2a216a04cc215040a2cea03bc4050ead008600b8021056a09bc01080170536008400b863c80870e64546820f157d0086021801706f616e403f84f304de16741a184510042094c24484dd026900862ce804309e6005c1bd85b900fe)))) (q (q (ReplayFast.packedGroup 6 0x64696800f054e0f6433685c3011600bc04c86390c5a022400c800f054e0c1c62e4099862a19ec20a856281270064044800f054e318c04480191a5a022c29d800f054e0f6433386470692024c32e88930d6e0d2c1418321063e1562049c0890032022c29d8d2d001e0a9c1ec866d0b86216c02786bb1221022e00c87d3011214ec696800f054e0f64333865d0ff2200435b8d5b0ffa19a466387f508ea0cac6e4843103d2074c0498101143e022c17e828717a606dc3f840938ed6047a00cc00f011214ec0088093003220043fc82db07ae020633386470cba01f46a68d59028635743fa40198032024c04489111bc219b42e180871b2a216a00cc093001e022400c83b7010100660498089001e0064040c081010e2422040cde10cda170c6ca88528033024c044853b011205d46f0866d0b8600bc333865d021e00640a181470102021c67f876d109e378433585cd02ea013c07786450146169a00ccde10cda170c333865d0c8e05d4087813d14563654427844b0e4221dc1a4832b0032380a049c00f01121ff4496891f02ea378c33685c300e324340438d9310ad003e04c8089000a01c404980b30fa604ec3fe804b00fa1fd423a8a49085e068c0078ae31a420c92059c099009e0224038853b0602213a049c09901262004027885a812707a404480710126371c1de810f0a7602cc51581431991024e08780b480e307a40388d2d03a602641ca80890a760f743338647016a013c049881d10b6215c4278d5d064e16bc1438557108902d604c80890ffa1f4c25287f508ea06a46e4407181320e54044853b021e02d409d86d30ffa20044cd87f105a6143403887f50b6a0f7423a87210c72321c3338a490792117c23586470862179c1738344816b043c1ca853b009e215c427817508ea36e4390869b08d50266044853b01320d5c4868089013214ec1ab8de1027a19ac0a385cd0a56213a04cc09910021f4c0f487fd01121a6409d87f508ea1c84524842f009a01f400280b5159214c429b8acd00d619e40988151064a10ac2aa40b5811a098400040998112026440085750cda1a3408784a50ffa1b4c0b487f508ea1c84211845f08623174183862d0bce1dac28484af1b590266044853b06ae24440b480890a760f7433685c3013602141ab88b90a760d5c08780b3077a0f7433685c30136050c24c83570eda02040178099060e18b42d080c1109d02ce151899911e502661de8c5c8113022439287fb01320002044c855048a1fec4858087011205a4492804f018a3654138860b0b820c3c2e689b301da034c48a4099809e2152044c92511321fec42a816d009e004448586bb013216f2002c089002200142198d9d0166031c02680b5109d031e0448005016604ec1c680f508fe1fd2059c7fb10aa1d6448540058276022400889270ffe2164027890f0ffe001404386bb07de16f419d80998c8e071c35a4089925624943fe8175081e037442b4083802e0da203cc72703d101963fc890910a6013c3054057877e046202ac3e707e210842128429030e0c72028c60102a101363e380510f6e01543df82b1009a32ca02ac055009b01343e280510f6e0ee43e3405580aa01943e680570f8d019628d8e0a80af1f240f387b908ee0b5c02687c50a1601440b587c90b261edc34e83a30cce0d2c1e480570f96167449e8d3f0502337a02bc4c7098a1eec64b87c280ab1ef402887b700aa1f3451687c680ab004402887b707360b243e5854f05561f2400b81ce809b1f1c3e480570f9a161c02a87b908ee01443db8dbb0cd6199c336869f19961a340328a2d0f7a043429282bb053e06ac03c8111197e07543dd81a30f96068402640798f921ee423b80e880cb01443db86970f7d015602a87cd00af146470587bf0f92004437287cb0f8e152c3e040558f8e01443db869703ce1efa028c7c900aa019402b805108e21f343df82b30f8e266c3de87c108ea164c0088d51196a189c30f864b0a82003c0de87c3064e183a032c05108e21f3402b87bf05661f1c00887b91aa2189c32581bd15ee1f0202bc61300ab014402a84710f9901563e280510f921f1c2c980110a160edc02b85f90f82015416381e70bfe1ee437687ba80ab1f1c3b387be80a3014402a86130f89015616687cd0f8e1f242c980110a160edc02a86b300af06f419383a480ab1f1c16687cd076e142c3e5805102f212c43e48ceb055a36d43de40518f960b343e684b10f8e1efc3f7825f1c8e1f0c3e2810b1af6053403c814a809b09bc000404599da005c73c402f809a020a013c0870b2603fa000c0010069008e0ad8041048100766388a5101d500360ad8120800b00144978927001a226c00e8a2d11ed0076002892f124e003444d83bd0ffe24ac2ab890f064e02ca006c90f002206f4495810b0ffe249c1938335089601f401780891af5001649387ff1256001444d89c91abe243c193844b06b200ba002c0051256249c2c98859018a003448c86eb0551003608688f705a603dc28c892702ee1ffc4958359075a0c9c487808708ea0d1c0688c9711c90016294892b124e164c0bb87ff0f0214f46488327121e021c23a844b0d6a191c32484030d0e22ec1ea835911ee246416980f9097e0ddc1e684870a1e14446ee84310bd500060138011000200140e48234800b00040138011160e00c4025800d060e) (ReplayFast.packedGroup 6 0x2940cc404980fe29fc5cf806d043216e4592404580ba18b43188c850cfe06cc156855080571224163807d09d5009e013859d0a0a130c0e482a303ce00ac00d81c100c60164008826b088a006402580b911421a0418382950612059c042809b0c5a11dc2c385bd190a156a015c59d007a136a013c59d03ce29f427f85c900aa064a00dc3cf0ba500660f480190736009c46b802b003620dc0248045009a00040f4839b04de22d406888d711b6164c51188cb118a1aec30585c1061e17341928e8302ca04bc446404d803207a41cd802704c220da013c04d105607a402688310102006c4198011004d01360f480190036013c130800104de0bcc176839b00e213c402688b100b601cc03e813718de0e02026c01b009e0984000801900e213c40f4826f05e60bb4022804d00f20192026c1e9000209bc0b6804d01a222b404388b2809b07a4000816d002216740448087009a184c03e81bd03fa04d2026c881056e0132043c1e9010e182c1f7830f077a0edc74183251ba204bc442408982da07a446086bb0b82170c2e6866d02ca378c4448613119d01e6068801b04c216240278a230036013c130800103d20bb40b68079017e092c2e7873f117901e628b8473110501ce0f488c700b6184c6da80d51199016e02d888680e3098402281e900321674746801b009e000413782ed0022294405d818d0ef2064412c83f91a620eec1d74065916622c445785871445016e032804d818a076200cc05b11aa016c41a801b03d2013446e8331111601c41dc801880e3013c02d807111b1013600d805b11b220d4027804d00e336ac1f7404d80b607a41de83b71116184c46840458036016c217804511b220d402788d503de230a022c07103d1006e02d81e90fd21f941cd87eb008a006c05b802106060aec3e78a2d0fb901161de83b70f9e184c3f1401b809a07a402d87e90fca00ac00d87e70b260f6c33585cd0b921f6c068825501da059405f85170f9d006e02581e900b61fa43f2802b009a0e6c024801b0fc6184c02281e900b61fa43f283bd00e20f1c192401b83d2016c3f4807100961f9c3f285930022167403980e707121f842688e8d0a9a054400d8451037a1f3a039c1e900b61fa43f283b700e21f9c2c9859d07b219ac32a80730fc2119c2e482f309521562039c5c9064a0de43ed4071816e002a02dc071036a01c40f480730092016c027807901030ef41db88170c2620ba03cc07100f2016e038802b0102016a039c0710056016c0398081809a0e34040407380e207a41988045009e02241dc8072811301c403cc05b009e10cc43b882a80e7382c28c882e80e301c42198073005601e41c680f5010311fc3ef4079809a07bc415407390621f943ac88be80e31f9c41988d302ea09b4066406796460674534406591ae0adc44340638bba069c0cd8b6e80b71f9c027883280931fac0278836808b1f3c0278816805705d40b8804c804700440058159002e008c0158573008a1a2c0a783d1019e04b4151800b002e043c0ac804905820b1c2f080050dd6016c09d828d06a20b4417288a10292189a022cdcb04a100ae2eb80cb01921a2c163814f0a3a1bac01583d08047032c005802303822c32011c1590bc2210414482230212252c0bc8569036e06ec0fa400b802e020c011800b0db60b040e08123025204b4345810f029e032c1b181e503da1abc029835111420a32011c00b0106005c21b84390022011436d81c1063e01940f480231d061d6c0ad85548047004421c80170106002c02281c100ca072436d843700460d0c00b86db02be01141b1806309da029a011c0110045019636d859d031e11b4011c3f908b60ccc7228362801700840f4800b03b610dc21c80110046002c01085ed03d1008e02280170db60cf4586845b1a19002e0108045002e1b6c033832300160b64011806480cf07a403c81551b8901960328035017a1452032c00500ce093c34b881880470c8c00b86db0016008416c843709a6008c03c80a90a29002e0328083004207a400b80450db638ec0058b0d015e07ec26980cb02e5019601081e9002201f40ae400b801607a202dc6ab06a60eac493402f820e0f42004c1c300e607fc02d80088033089c468400f852e1d92002c005011200bc00c800f0022019430a808110a6215c1db8070810300640078615005e022402783891226245c1db83ef010e0392032c005005e0064044801101021a0c032804f0139019600c80890e0e00bc0ba800104e226cc187860b00ca0edc488408182ea14ec1ed86670cda19742e18081009e1aec04d8097121224440a180691a9a3562040c85700e3009c4274005800a01c42688da1076209c4022407180e202240178175003214ec00780110e6a020442b8027077a20740de83270d6a193432385c70d0e355a040c089001e1cd40178175009e0e2413089170002182c0f7808d042101c60178019001e185442d87231b42013c1388000805f003c044802f0fee0e24026402f800a00bc3fc84d11ba20c64506852102a100be01787d30032200404483b70ffa004409d80811bc500be0448019100205a46f18669198e0dc4026400f801e00660098004801f02240078019011600bc44b892310a6013c16a402f811214ec00c8d2d001e0a9c1ec866d0b86022c038808b0112006400782a70022009c04980890a76)) (q (ReplayFast.packedGroup 6 0x77c0f0842d07a203c40b182ce802717cc0e08481002a02840038029086e10e427982ed09be00dc121830702a605340ad80db0c6e18cc0c281e50b761a14079848f0026043c0038001020a014c03787470ede0ca4302401380260b3a00ac1c10902074c0148001003612ec27b84f1064a00540ef81e118e60a0c35c8231003a0b040928451074e188200ec2ed08fa0a3a00dc48103a60bb400284df000e000400d8027002a008c0f08d23060e0c9400e873104ae260c3198d2104621664017865906d636841c8838f03720b7c0b7837e8053001c0008c8103a200a405081e30012010c31e819d0bf615ec210815d134218ac271801e805332040e88001001e0824192830f1d3a00c456886b1060e18b46438029003306ac003800100321cbc2538e3317f22ddc0d18a90806f001c000863b041e0b2a01acd77011e11ba011c00700020e1c0d48022802b0004332803115a20f94358400d961a005c0038001002a1c0c01681a5001900ce00383bf092d00b600081a7035200d2015c19d0af5002e003872b0352002a014c1e704f500760038001045206a400e4027800e000431a4023800e2fcc1078c60803b001c2044003800e0da400b8002802b00040358213006900361048bdc8017001c000806b043208245314009800e086c0c040078012005c00680070016056400a81db01860ad40118251015a12ca005c009001a001c010801500160024003800d0022057400b80290569005600380090022005c00a8369015e0a742dc81d0802b000428a821b024d002e00a81630cc10026004800d03ce002a007c00100bd002e03f800d000e0004138822b1c960864105800b015e19bc2dc81cc801700040134009801a001c0f3800b015e0044007866f036e07440048cbc801f0014000825b006a1c0c10d8144801b003403f802b015e003c14e85b90901003e006802b015e04fc0f480d705ea01fc003801d001e00b43378c710b721204149832f000215641b087b50a4e325c0194031806206740eb403180021362016c001041500762e4801c8057020c00681e901ae001c000800f0432009e03381a90205003e0008e4a801b001c007800d0046009a007c00f002e009a007c00f000e07a400880010e96009c010815910821784126835b003e00cc6b08e6b024e14cc28a40278002128a007c007001b0ad400b800b800200340d84007801617cc005822d05da07a4003800f00163204015800b048a001c05f82a303d60bb400283ed0c46180c10f84ad03d202bc14c84fb07fe11ec0ab81f9004d00ae0058c81000e00040058245017e0a8c0f582ed000a0fb43118603043e12b40f4822b03a607040e4801109be009c13e86b115a219942ac8dfb09d219042f88c8502de196c33e83930b521a9a007c14f07a1002e00380af0002002c17882bb03ce0b1c33785e1089e0fcc1f58545003e0652005c007001e21041f983eb0056002c21d402b800200dc53e400f83d2001400381c10392004405780bf054607ac007800b0046056412d85e107da0b0c3118603043e00942cf8196804b000401a80250c1a39ac04a86ee801f07a4003800103820044057802d025600ac0c481970316003c2cf402d83d2001c05785030056065c01382c30b3d00ae0008a7c804f1abc1b1400f8a0601441b08c970d51001e00382ed04f6001c2f9800706d20bb427b81e9014219e41fb8716800f07241b4801700021284145812b095a001c177802703ce049c3a0862a800f0da400b8001039607040028077001e0004168825b006a00c40d48c3b000e2f22012c0010df2334c37d400f8002003a00dc21d0ca5003610980de8007106c39d4001801a00041b484191a2e00ac19180b8800301b4000841904ca00ac0014001802e0034025801b0002069c1f0401b802e0034036854704ce15dc00d82190919006e07d8132801b01b4012804b00360a8c10982190412000404683b505e600ac1b48017005a00e409f800d069a12cc1498291065e05840ee8d1f050900e63bd872a805b0ed4151801100da135404f803d0cea15dc1978ad716760c1c31882af1652076c0308d7f0322358c683811a80570234008806d0056099200dc06d09aa009401684191a2e099418386370b7600e40468323021e00ec00d819f1bfa380c5b58b9508b2071201cc0230de500b6025802d0072085410e820d0002151c041803b033e00fc04682f30a8e0ed426a804516e6027c0ed819104660242022c08d05e6151c036834d001a0a44149828502c2371468f403f8c7a0d547384039838204ca016c06d004a012c01680390266151c00081a704b608141b48005002e12741a68b38807300940258038805b0094025802d007308540008547096500b6036804b03b2151c00081a704b608141b48005002e0bc41b781f3167100960258025009a000403f81c90386013c00b808d12b224ec179802d007200fc03e833d00aa0c1c3168639066e01145cc813300761e1c209820d033e0c5c5b982dd088d0116318867f043201240228059033e14dc59040498092067c5b1405981fa15445974055809a012c000804f002e02344ac893b00fa00e417981c9004a0cdc1334045966201145b0404f92b200e4026804b00020234179802500fa0cdc1b4404d8646069c0e4821300750126000807f0392012449d806b0432082410d8a6b152e) (q (ReplayFast.packedGroup 3 0xc03d8075038607240038001001617ec192801303ce09cc023817f0069004e0008a1b0cca2b4401887b50281000e0038013001a004c01681c1000e000c05f80150036074c00c801700ae0d4414683e50065006e016800300021a2c251801f1ac100660038001064a348c05840158002049c10782170049004e1228007000200a400981d105b200540f3815d036e001400c80a1001200ac02140198002003c19282a505660c3c47e87f30cae241200ac02900260744003800103d207dc08e800f064a0644104830f00622b4435883070c7e0062009c02903820bb42408015014213cc27d8439086e0da42f98013191e) (ReplayFast.packedGroup 2 0x4400181c90002001c00640018006072403e800b000e000400280a1004207dc00480430c7a06742bd81df02f602aa002c003039201f400581c305b201a40008325001e0c3c00981e7000a1dac69682b3056222ac3aa889e8017000c0e480070002002c0508009008618f40ce85fb0af6108402080aa8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19763 : (runProg 6 (evenMask 217) (s19763,get4 s19763 0) p19763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s19763 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4858 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1286 u90 90),Z6482,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2538 113),(R Z7626 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3564⟩,⟨⟨(R u15 Z302 15),(R Z5094 u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1464,Z6778,Z1464,Z1464⟩,Z2860,Z3816⟩,⟨⟨(R u15 Z632 15),Z5697,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6977 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3120 u108 108),(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6056,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2238 u108 108),Z7332,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3263 127),Z4547⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4916 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z6552 u98 98) u108 108),Z1341,Z1341⟩,⟨(R u113 Z2624 113),(R Z7649 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩,⟨⟨(R u1 Z408 1),Z5178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1499,Z6821,Z1499,Z1499⟩,(R u113 Z2947 113),Z3861⟩,⟨⟨Z702,Z5745,Z702,Z702⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7064 u110 110),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u127 Z3164 127),Z4148⟩,⟨⟨(R u20 Z979 20),Z6164,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2313,Z7352,Z2313,Z2313⟩,Z3317,Z4692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4989 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1392,Z6668,Z1392,Z1392⟩,⟨(R u49 Z2705 49),(R Z7688 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3666⟩,⟨⟨Z460,(R (R Z5485 u103 103) u120 120),Z460,Z460⟩,⟨(R u86 Z1534 86),(R Z6845 u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R Z3013 u90 90),Z3885⟩,⟨⟨(R u15 Z731 15),(R Z5859 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7108 u98 98),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3210,Z4362⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6292,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7424 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3394,(R (R (R Z4743 u72 72) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5034 u76 76) u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z6732,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),(R Z7767 u98 98),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,Z3739⟩,⟨⟨Z569,(R Z5604 u112 112),Z569,Z569⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,Z3079,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z757 79),Z5972,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2172 106),Z7149,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3241 63),(R Z4498 u112 112)⟩,⟨⟨(R u88 Z1162 88),Z6420,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2515 49),Z7577,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462,(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4892 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6500,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2572 113),(R Z7633 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3575⟩,⟨⟨(R u15 Z317 15),(R Z5099 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1478,Z6790,Z1478,Z1478⟩,(R (R Z2883 u24 24) u40 40),Z3827⟩,⟨⟨(R u79 Z647 79),(R Z5727 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z6981,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,(R u63 Z3125 63),(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z960,Z6106,Z960,Z960⟩,⟨Z2249,(R Z7339 u110 110),Z2249,Z2249⟩,(R u63 Z3267 63),(R Z4626 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4920 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1366,Z6572,Z1366,Z1366⟩,⟨(R u113 Z2635 113),(R Z7662 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R u1 Z426 1),(R Z5189 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,Z6826,Z1504,Z1504⟩,(R u113 Z2956 113),Z3868⟩,⟨⟨Z709,(R Z5749 u112 112),Z709,Z709⟩,⟨Z1885,Z7069,Z1885,Z1885⟩,Z3177,(R Z4178 u120 120)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z6246,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2339,(R Z7361 u98 98),Z2339,Z2339⟩,Z3322,(R (R Z4710 u112 112) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4999 u76 76) u120 120),Z139,Z139⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z6688 u108 108),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u113 Z2727 113),(R Z7696 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R u106 Z492 106),Z5497,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u86 Z1541 86),(R (R Z6874 u108 108) u110 110),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u63 Z3030 63),(R Z3978 u72 72)⟩,⟨⟨(R u15 Z741 15),(R Z5864 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),Z7115,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3225,Z4426⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z6312 u98 98),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7431,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3415,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5044 u76 76) u120 120),Z247,Z247⟩,⟨(R u20 Z1412 20),Z6745,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u86 Z2788 86),Z3759⟩,⟨⟨Z581,(R (R Z5628 u103 103) u112 112),Z581,Z581⟩,⟨(R Z1630 u24 24),Z6934,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3094,(R Z4046 u72 72)⟩,⟨⟨(R u15 Z761 15),(R Z5992 u98 98),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),Z7295,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,(R u127 Z3249 127),Z4508⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z6444,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u113 Z2526 113),Z7585,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3467,(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4899 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1298 26),(R Z6520 u110 110),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2597 49),(R Z7639 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5137,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1490,Z6810,Z1490,Z1490⟩,(R u49 Z2926 49),Z3831⟩,⟨⟨Z676,(R Z5731 u103 103),Z676,Z676⟩,⟨Z1783,(R Z7033 u110 110),Z1783,Z1783⟩,(R u63 Z3139 63),(R Z4116 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6124,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7343 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3271 63),(R (R Z4638 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4962 u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,Z6608,Z1375,Z1375⟩,⟨(R u20 Z2654 20),(R Z7680 u108 108),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3635⟩,⟨⟨(R u65 Z441 65),(R Z5439 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1512 26),Z6830,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u26 Z2978 26),Z3876⟩,⟨⟨(R Z719 u110 110),(R (R Z5824 u103 103) u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1896 u38 38),Z7079,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3194,Z4322⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6260,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2344 u110 110),Z7395,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3327,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5006 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1400,Z6704,Z1400,Z1400⟩,⟨(R u113 Z2738 113),(R Z7724 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u15 Z518 15),Z5501,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6881,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3050 127),(R Z4006 u72 72)⟩,⟨⟨(R u79 Z746 79),(R Z5871 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2104 u42 42),Z7119,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3229 u110 110),(R Z4458 u120 120)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z6332 u108 108),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7441,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3437,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),(R Z5049 u76 76),(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6766,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u102 (R u86 Z2799 86) 102),Z3763⟩,⟨⟨Z588,(R Z5650 u120 120),Z588,Z588⟩,⟨(R u88 Z1647 88),(R Z6966 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z3101,(R Z4070 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z6012 u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2193,Z7320,Z2193,Z2193⟩,(R u127 Z3253 127),Z4530⟩,⟨⟨(R u26 Z1242 26),(R Z6456 u98 98),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u113 Z2530 113),(R (R Z7593 u98 98) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524,(R Z4838 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4908 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6536 u98 98),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u49 Z2610 49),(R Z7644 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5144 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1494,Z6817,Z1494,Z1494⟩,Z2935,Z3848⟩,⟨⟨Z690,Z5741,Z690,Z690⟩,⟨(R u100 Z1799 100),Z7056,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3153 127),Z4130⟩,⟨⟨Z969,Z6140,Z969,Z969⟩,⟨Z2301,(R Z7348 u108 108),Z2301,Z2301⟩,(R u127 Z3291 127),Z4676⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4980 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1387,Z6628,Z1387,Z1387⟩,⟨(R u100 Z2687 100),(R Z7684 u110 110),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3642⟩,⟨⟨(R u65 Z450 65),(R Z5456 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1524 u22 22),(R Z6835 u110 110),(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u106 Z2997 106),Z3881⟩,⟨⟨(R Z723 u110 110),(R (R Z5834 u103 103) u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1923 u103 103),Z7104,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3199,(R Z4354 u112 112)⟩,⟨⟨(R u86 Z1052 86),(R Z6280 u110 110),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2352,(R Z7413 u98 98),Z2352,Z2352⟩,Z3378,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5010 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,Z6719,Z1404,Z1404⟩,⟨(R u113 Z2745 113),Z7730,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3729⟩,⟨⟨(R u79 Z551 79),(R Z5506 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6889,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3061 127),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u79 Z750 79),Z5942,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2110 106),Z7125,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3235 63),Z4466⟩,⟨⟨(R Z1154 u24 24),Z6404,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2477,(R Z7573 u108 108),Z2477,Z2477⟩,Z3455,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5053 u76 76) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6774 u108 108),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u63 Z2826 63),Z3774⟩,⟨⟨(R u15 Z621 15),Z5662,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6970,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3112,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z787 79),Z6028,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2214,(R Z7328 u110 110),Z2214,Z2214⟩,(R u127 Z3257 127),(R Z4540 u112 112)⟩,⟨⟨Z1274,(R Z6473 u108 108),Z1274,Z1274⟩,⟨(R u113 Z2534 113),Z7609,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3542,(R Z4854 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1287,Z6484,Z1287,Z1287⟩,⟨(R u113 Z2540 113),(R Z7629 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3566⟩,⟨⟨(R u15 Z305 15),Z5096,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1469,Z6780,Z1469,Z1469⟩,Z2870,Z3817⟩,⟨⟨(R u15 Z634 15),(R Z5704 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6978 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3121 u108 108),(R Z4100 u76 76)⟩,⟨⟨Z917,(R Z6088 u110 110),Z917,Z917⟩,⟨(R Z2240 u108 108),(R Z7333 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3264,Z4548⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4917 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R (R Z6556 u98 98) u110 110),Z1343,Z1343⟩,⟨(R u113 Z2632 113),(R Z7650 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u1 Z415 1),Z5182,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6823,Z1500,Z1500⟩,(R u113 Z2952 113),Z3863⟩,⟨⟨Z703,Z5746,Z703,Z703⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7065,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u127 Z3165 127),(R Z4158 u103 103)⟩,⟨⟨(R u20 Z980 20),Z6236,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2318,(R Z7356 u98 98),Z2318,Z2318⟩,Z3318,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4990 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,Z6672,Z1393,Z1393⟩,⟨(R u49 Z2706 49),(R Z7691 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨(R u26 Z465 26),(R Z5486 u103 103),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u86 Z1535 86),(R Z6847 u98 98),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z3018,Z3886⟩,⟨⟨(R u15 Z732 15),(R Z5860 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z7109,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3216,Z4364⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6300,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2374 u38 38) u42 42),Z7426,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3395,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5035 u76 76) u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z6735,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R Z7787 u108 108) u110 110),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,Z3746⟩,⟨⟨Z578,(R Z5605 u120 120),Z578,Z578⟩,⟨(R Z1627 u24 24),(R Z6927 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3085,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z758,Z5980,Z758,Z758⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z7170,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,(R u63 Z3245 63),(R Z4500 u112 112)⟩,⟨⟨(R u88 Z1165 88),(R Z6432 u108 108),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u49 Z2518 49),(R Z7578 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463,(R Z4808 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4894 u72 72) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1295 26),Z6504,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7634,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3577⟩,⟨⟨(R u15 Z320 15),Z5100,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,Z6806,Z1479,Z1479⟩,(R (R Z2884 u24 24) u40 40),Z3828⟩,⟨⟨(R u79 Z648 79),(R (R Z5728 u103 103) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),Z6989,(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50)⟩,(R u63 Z3127 63),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z961,Z6108,Z961,Z961⟩,⟨Z2252,Z7340,Z2252,Z2252⟩,(R u63 Z3268 63),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4958 u76 76) u103 103),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1369,(R Z6588 u110 110),Z1369,Z1369⟩,⟨(R u113 Z2636 113),Z7675,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R Z5191 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1506 26),Z6827,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2958 113),Z3873⟩,⟨⟨Z711,(R Z5750 u120 120),Z711,Z711⟩,⟨Z1886,Z7070,Z1886,Z1886⟩,Z3182,(R Z4180 u120 120)⟩,⟨⟨Z1023,Z6248,Z1023,Z1023⟩,⟨Z2340,(R Z7389 u108 108),Z2340,Z2340⟩,Z3323,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5000 u76 76),Z141,Z141⟩,⟨(R u26 Z1397 26),(R Z6692 u110 110),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2731 113),Z7702,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨(R u106 Z503 106),Z5498,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1542,(R Z6875 u108 108),Z1542,Z1542⟩,(R u63 Z3037 63),(R Z3990 u72 72)⟩,⟨⟨(R u79 Z742 79),(R Z5867 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,Z7116,Z2083,Z2083⟩,(R Z3226 u110 110),Z4450⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6316,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7432,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3420,(R (R Z4749 u72 72) u76 76)⟩⟩,⟨⟨⟨Z249,(R Z5045 u76 76),Z249,Z249⟩,⟨Z1413,Z6746,Z1413,Z1413⟩,(R u102 (R u86 Z2789 86) 102),Z3760⟩,⟨⟨Z585,(R Z5630 u103 103),Z585,Z585⟩,⟨(R Z1631 u24 24),Z6959,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3095,(R Z4050 u76 76)⟩,⟨⟨(R u15 Z762 15),Z5996,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2189,Z7296,Z2189,Z2189⟩,(R u127 Z3250 127),(R Z4522 u103 103)⟩,⟨⟨Z1235,Z6446,Z1235,Z1235⟩,⟨(R u113 Z2527 113),Z7587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4900 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6521,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u49 Z2598 49),Z7640,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨Z354,(R Z5140 u103 103),Z354,Z354⟩,⟨Z1491,(R Z6813 u108 108),Z1491,Z1491⟩,(R u49 Z2927 49),Z3832⟩,⟨⟨Z682,Z5738,Z682,Z682⟩,⟨(R Z1786 u36 36),Z7036,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3140 63),(R Z4118 u76 76)⟩,⟨⟨(R Z965 u84 84),Z6128,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2268 u36 36) u42 42),Z7344,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u63 Z3272 63),(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4963 u76 76) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1376,(R Z6612 u108 108),Z1376,Z1376⟩,⟨(R u20 Z2665 20),(R Z7681 u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3637⟩,⟨⟨(R u65 Z446 65),(R Z5440 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1513 26),Z6831,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R (R Z2986 u42 42) u50 50),Z3878⟩,⟨⟨(R Z720 u110 110),(R Z5826 u103 103),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1905 102),Z7095,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3195,(R Z4340 u103 103)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6264,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2345 u110 110),Z7396,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3345,(R Z4726 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5007 u76 76),Z194,Z194⟩,⟨Z1401,Z6708,Z1401,Z1401⟩,⟨(R u113 Z2739 113),(R Z7726 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩,⟨⟨(R u15 Z519 15),(R (R Z5503 u112 112) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6882,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3051 127),(R Z4007 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5872 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2105 u42 42),Z7120,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3232 63),(R Z4460 u120 120)⟩,⟨⟨Z1129,(R Z6336 u110 110),Z1129,Z1129⟩,⟨Z2466,(R (R Z7448 u98 98) u108 108),Z2466,Z2466⟩,Z3451,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5050 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6767,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2806,Z3764⟩,⟨⟨Z590,(R Z5655 u103 103),Z590,Z590⟩,⟨(R u88 Z1649 88),(R Z6967 u110 110),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z3106,(R Z4072 u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z6016 u110 110),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2197,Z7321,Z2197,Z2197⟩,(R u127 Z3254 127),Z4536⟩,⟨⟨Z1248,Z6460,Z1248,Z1248⟩,⟨(R u113 Z2531 113),(R Z7594 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3525,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4909 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6540 u98 98),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u113 Z2621 113),(R Z7646 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3604⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5146,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1495,Z6818,Z1495,Z1495⟩,(R u113 Z2940 113),Z3854⟩,⟨⟨Z691,Z5742,Z691,Z691⟩,⟨(R u100 Z1800 100),Z7057,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3154 127),Z4138⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6148,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2302,(R Z7349 u110 110),Z2302,Z2302⟩,(R u127 Z3294 127),(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4983 u76 76) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1388,(R Z6656 u108 108),Z1388,Z1388⟩,⟨(R (R Z2695 u84 84) u120 120),Z7685,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3644⟩,⟨⟨(R u65 Z452 65),Z5462,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1528 86),Z6836,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u106 Z3003 106),Z3882⟩,⟨⟨(R u15 Z726 15),Z5855,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7105,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3200,(R Z4356 u112 112)⟩,⟨⟨(R u86 Z1057 86),Z6284,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2358,(R Z7418 u108 108),Z2358,Z2358⟩,Z3380,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5011 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z6720,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2750,Z7731,Z2750,Z2750⟩,Z3730⟩,⟨⟨(R u79 Z555 79),(R Z5507 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6890,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3062 127),(R Z4026 u72 72)⟩,⟨⟨(R u79 Z751 79),Z5956,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2112 106),Z7126,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3236 63),Z4470⟩,⟨⟨(R u88 Z1156 88),Z6408,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2478 u40 40),(R Z7574 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5054 u76 76) u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6775 u110 110),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u127 Z2847 127),Z3794⟩,⟨⟨(R u15 Z622 15),(R (R Z5683 u103 103) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6971,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3115,(R Z4080 u76 76)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z6032,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2230,Z7329,Z2230,Z2230⟩,(R u127 Z3258 127),(R Z4542 u120 120)⟩,⟨⟨(R Z1282 u90 90),(R Z6474 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2535 113),(R Z7618 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3543,(R (R Z4855 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4881 u72 72) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6488,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2568 113),Z7631,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3572⟩,⟨⟨(R u15 Z308 15),Z5097,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,Z6781,Z1470,Z1470⟩,(R Z2881 u24 24),Z3823⟩,⟨⟨(R u79 Z645 79),(R Z5706 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6979,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3122 u108 108),(R Z4102 u76 76)⟩,⟨⟨(R u20 Z922 20),Z6092,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2241,Z7334,Z2241,Z2241⟩,(R u63 Z3265 63),Z4550⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4918 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1363,(R Z6560 u98 98),Z1363,Z1363⟩,⟨(R u113 Z2633 113),(R Z7651 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u1 Z421 1),(R Z5184 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1501 26),(R Z6824 u108 108),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2953 113),Z3864⟩,⟨⟨Z705,(R (R Z5747 u112 112) u120 120),Z705,Z705⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z7066,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R u127 Z3166 127),(R Z4174 u112 112)⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6242,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2319,(R (R Z7358 u98 98) u110 110),Z2319,Z2319⟩,Z3320,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4991 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R Z6676 u108 108) u110 110),Z1394,Z1394⟩,⟨(R u49 Z2707 49),(R (R Z7692 u98 98) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩,⟨⟨(R u26 Z471 26),(R Z5487 u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1536,(R Z6858 u108 108),Z1536,Z1536⟩,(R u63 Z3024 63),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z734 15),Z5862,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1998 u40 40),(R Z7113 u108 108),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3221,Z4366⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6301,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2401,(R Z7429 u108 108),Z2401,Z2401⟩,Z3397,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5042 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1410 26),Z6736,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z7847 u108 108),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,Z3756⟩,⟨⟨Z579,Z5606,Z579,Z579⟩,⟨(R Z1628 u24 24),Z6929,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3088,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u15 Z759 15),Z5981,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),Z7171,(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,(R u63 Z3247 63),(R Z4502 u120 120)⟩,⟨⟨Z1181,(R Z6436 u110 110),Z1181,Z1181⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z7583 u108 108),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,Z3464,(R (R Z4809 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4897 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6512,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2594,Z7637,Z2594,Z2594⟩,Z3578⟩,⟨⟨(R u79 Z340 79),Z5101,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1480,Z6807,Z1480,Z1480⟩,(R (R Z2885 u24 24) u40 40),Z3829⟩,⟨⟨(R u79 Z660 79),(R (R Z5729 u103 103) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),Z6991,(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50)⟩,(R u63 Z3128 63),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z962,Z6112,Z962,Z962⟩,⟨Z2261,Z7341,Z2261,Z2261⟩,(R u63 Z3269 63),(R (R Z4634 u103 103) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4960 u76 76),Z88,Z88⟩,⟨Z1370,Z6592,Z1370,Z1370⟩,⟨Z2645,(R (R Z7678 u108 108) u110 110),Z2645,Z2645⟩,Z3632⟩,⟨⟨(R u65 Z437 65),(R Z5435 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1507 26),Z6828,(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2965,Z3874⟩,⟨⟨Z714,(R Z5751 u120 120),Z714,Z714⟩,⟨(R Z1893 u38 38),Z7071,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3186,Z4182⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z6255 u98 98),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2342 u110 110),(R Z7391 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3324,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z5001 u76 76),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u26 Z1398 26),(R Z6696 u110 110),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2732 113),Z7709,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5499 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u86 Z1546 86),(R Z6877 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u127 Z3045 127),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z743 79),(R (R Z5869 u112 112) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2096,Z7117,Z2096,Z2096⟩,(R Z3227 u110 110),(R Z4454 u112 112)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6320,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7433,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3434,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R Z5046 u76 76),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R u20 Z1414 20),Z6747,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u86 Z2797 86),Z3761⟩,⟨⟨Z586,(R (R Z5647 u112 112) u120 120),Z586,Z586⟩,⟨(R u88 Z1643 88),Z6960,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z3097,(R Z4062 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6000,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2191,(R Z7303 u110 110),Z2191,Z2191⟩,(R u127 Z3251 127),(R Z4523 u103 103)⟩,⟨⟨(R u26 Z1236 26),Z6448,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2528 113),(R Z7589 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4901 u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6524,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u49 Z2606 49),Z7641,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3593⟩,⟨⟨Z364,Z5142,Z364,Z364⟩,⟨Z1492,Z6815,Z1492,Z1492⟩,(R u49 Z2929 49),Z3841⟩,⟨⟨Z688,(R Z5739 u112 112),Z688,Z688⟩,⟨(R Z1788 u36 36),Z7053,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3151 127),(R Z4119 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6132 u98 98),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2295,Z7345,Z2295,Z2295⟩,(R u63 Z3273 63),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4964 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1381,(R Z6616 u110 110),Z1381,Z1381⟩,⟨(R (R Z2668 u36 36) u50 50),(R Z7682 u110 110),(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,Z3639⟩,⟨⟨(R u65 Z447 65),Z5442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,Z6833,Z1516,Z1516⟩,Z2992,Z3879⟩,⟨⟨(R Z721 u110 110),(R (R Z5828 u103 103) u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1906 102),Z7096,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3196,Z4346⟩,⟨⟨(R Z1049 u17 17),Z6272,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2347,Z7397,Z2347,Z2347⟩,Z3372,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5008 u76 76) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1402 20),Z6712,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2743 113),(R Z7727 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩,⟨⟨(R u15 Z531 15),(R Z5504 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6883,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3056 127),(R Z4008 u72 72)⟩,⟨⟨(R u79 Z748 79),Z5882,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2107 u42 42),(R Z7123 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3233 63),Z4462⟩,⟨⟨(R Z1151 u24 24),Z6340,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2467,Z7567,Z2467,Z2467⟩,Z3452,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6768,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u63 Z2814 63),Z3765⟩,⟨⟨Z591,(R Z5659 u112 112),Z591,Z591⟩,⟨(R u88 Z1650 88),Z6968,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z3108,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z767 15),Z6020,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2198,(R Z7322 u98 98),Z2198,Z2198⟩,(R u127 Z3255 127),(R Z4538 u112 112)⟩,⟨⟨(R Z1261 u17 17),Z6464,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u113 Z2532 113),(R Z7596 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536,(R (R Z4851 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4910 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6548 u98 98),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u113 Z2622 113),(R (R Z7647 u98 98) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5147,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1496,(R Z6819 u98 98),Z1496,Z1496⟩,(R u113 Z2943 113),Z3858⟩,⟨⟨Z694,(R Z5743 u112 112),Z694,Z694⟩,⟨(R Z1817 u103 103),(R Z7058 u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z3162 127),Z4142⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z6156 u110 110),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2303,Z7350,Z2303,Z2303⟩,(R u127 Z3297 127),Z4688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4987 u76 76) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1389,(R Z6660 u110 110),Z1389,Z1389⟩,⟨Z2700,Z7686,Z2700,Z2700⟩,Z3647⟩,⟨⟨Z455,(R Z5482 u103 103),Z455,Z455⟩,⟨Z1529,Z6837,Z1529,Z1529⟩,(R u106 Z3005 106),Z3883⟩,⟨⟨(R u15 Z727 15),Z5856,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7106,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3201,(R Z4358 u120 120)⟩,⟨⟨(R u86 Z1058 86),Z6288,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2364,Z7420,Z2364,Z2364⟩,Z3392,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5030 u76 76) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1406 26),Z6728,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2753,(R (R (R Z7759 u98 98) u108 108) u110 110),Z2753,Z2753⟩,Z3733⟩,⟨⟨(R u79 Z556 79),Z5508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6919,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3063 127),(R Z4030 u72 72)⟩,⟨⟨(R u79 Z753 79),Z5960,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2115 106),Z7127,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3237 63),(R Z4482 u103 103)⟩,⟨⟨(R u88 Z1159 88),(R Z6412 u98 98),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2479 u40 40),Z7575,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3458,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5055 u76 76) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1447,Z6776,Z1447,Z1447⟩,(R u127 Z2850 127),Z3810⟩,⟨⟨(R u15 Z630 15),(R Z5686 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6972 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3118 u108 108),(R (R Z4090 u76 76) u103 103)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6040,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2236 u108 108),Z7330,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3260 127),(R Z4544 u120 120)⟩,⟨⟨(R Z1283 u90 90),(R Z6476 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2536 113),(R (R Z7623 u108 108) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3559,(R (R Z4856 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),(R (R Z4890 u72 72) u112 112),(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨(R u26 Z1291 26),Z6492,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2569 113),Z7632,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3574⟩,⟨⟨(R u15 Z309 15),(R Z5098 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1471,Z6782,Z1471,Z1471⟩,(R (R Z2882 u24 24) u40 40),Z3826⟩,⟨⟨(R u79 Z646 79),(R Z5726 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),Z6980,(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42)⟩,(R Z3123 u108 108),(R Z4104 u76 76)⟩,⟨⟨(R u20 Z923 20),Z6100,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2248,(R Z7338 u108 108),Z2248,Z2248⟩,(R u63 Z3266 63),Z4552⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4919 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1364,(R Z6568 u98 98),Z1364,Z1364⟩,⟨(R u113 Z2634 113),(R Z7655 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨(R u1 Z424 1),(R (R Z5187 u112 112) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1503,(R Z6825 u110 110),Z1503,Z1503⟩,(R u113 Z2955 113),Z3866⟩,⟨⟨Z708,(R Z5748 u112 112),Z708,Z708⟩,⟨Z1871,Z7067,Z1871,Z1871⟩,Z3175,(R Z4175 u112 112)⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6244,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2338,(R Z7359 u98 98),Z2338,Z2338⟩,Z3321,Z4704⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4996 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1395 26),(R Z6680 u108 108),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2719 49),(R Z7694 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R Z5495 u112 112),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨(R u86 Z1540 86),(R Z6869 u108 108),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u63 Z3025 63),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u15 Z735 15),(R (R Z5863 u112 112) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2001 u40 40),(R Z7114 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3224 u110 110),Z4422⟩,⟨⟨(R u86 Z1111 86),Z6304,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7430 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3399,(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨Z244,(R (R Z5043 u76 76) u112 112),Z244,Z244⟩,⟨(R u20 Z1411 20),Z6737,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u102 Z2787 102),Z7852,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3758⟩,⟨⟨Z580,Z5607,Z580,Z580⟩,⟨Z1629,Z6931,Z1629,Z1629⟩,Z3093,(R Z4042 u72 72)⟩,⟨⟨(R u15 Z760 15),Z5984,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z7294,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u127 Z3248 127),(R Z4504 u120 120)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6440,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u113 Z2525 113),(R Z7584 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465,(R (R Z4810 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6516 u108 108),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u49 Z2595 49),(R Z7638 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3579⟩,⟨⟨(R u79 Z343 79),Z5127,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1483,(R Z6808 u98 98),Z1483,Z1483⟩,Z2912,Z3830⟩,⟨⟨Z671,(R Z5730 u103 103),Z671,Z671⟩,⟨Z1765,(R Z7031 u110 110),Z1765,Z1765⟩,(R u63 Z3137 63),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z963,Z6120,Z963,Z963⟩,⟨(R (R Z2263 u36 36) u42 42),Z7342,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3270 63),(R (R Z4636 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4961 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1371,Z6600,Z1371,Z1371⟩,⟨Z2647,(R Z7679 u108 108),Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u65 Z440 65),Z5437,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,(R Z6829 u98 98),Z1510,Z1510⟩,(R u26 Z2972 26),Z3875⟩,⟨⟨Z718,Z5752,Z718,Z718⟩,⟨(R Z1894 u38 38),Z7074,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3191,Z4318⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R Z6256 u98 98),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2343 u110 110),(R Z7392 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3326,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5004 u76 76) u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1399 20),(R Z6700 u110 110),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2733 113),Z7720,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩,⟨⟨Z512,(R Z5500 u120 120),Z512,Z512⟩,⟨(R Z1549 u90 90),(R Z6878 u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z3049 127),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z744 79),(R (R Z5870 u112 112) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2099,(R Z7118 u98 98),Z2099,Z2099⟩,(R Z3228 u110 110),(R Z4456 u112 112)⟩,⟨⟨(R u86 Z1122 86),Z6328,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3436,(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R (R Z5047 u76 76) u112 112),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1427,Z6764,Z1427,Z1427⟩,(R u102 (R u86 Z2798 86) 102),Z3762⟩,⟨⟨Z587,(R Z5648 u112 112),Z587,Z587⟩,⟨(R u88 Z1646 88),(R Z6961 u98 98),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z3099,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6008,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2192,Z7304,Z2192,Z2192⟩,(R u127 Z3252 127),(R Z4524 u103 103)⟩,⟨⟨(R u26 Z1241 26),Z6449,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u113 Z2529 113),(R Z7591 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3522,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4906 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6532,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u49 Z2608 49),Z7642,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3595⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5143,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1493,Z6816,Z1493,Z1493⟩,(R u49 Z2932 49),Z3847⟩,⟨⟨Z689,(R Z5740 u120 120),Z689,Z689⟩,⟨(R Z1789 u36 36),Z7055,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3152 127),(R Z4120 u76 76)⟩,⟨⟨(R Z967 u84 84),Z6136,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2300,Z7347,Z2300,Z2300⟩,(R u63 Z3274 63),(R Z4646 u103 103)⟩⟩,⟨⟨⟨Z113,(R Z4965 u76 76),Z113,Z113⟩,⟨Z1382,Z6620,Z1382,Z1382⟩,⟨(R u100 Z2681 100),(R Z7683 u110 110),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3641⟩,⟨⟨(R u65 Z449 65),(R Z5450 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1519 26),(R Z6834 u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u106 Z2994 106),Z3880⟩,⟨⟨(R Z722 u110 110),(R (R Z5833 u103 103) u112 112),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1907 102),(R Z7097 u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,Z3197,Z4350⟩,⟨⟨(R u86 Z1051 86),(R Z6276 u108 108),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2351,Z7411,Z2351,Z2351⟩,Z3375,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5009 u76 76) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u20 Z1403 20),Z6715,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2744 113),(R Z7729 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3726⟩,⟨⟨(R u79 Z550 79),(R Z5505 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6888,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3057 127),(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u79 Z749 79),Z5910,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2108 u42 42),(R Z7124 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3234 63),Z4464⟩,⟨⟨(R Z1153 u24 24),Z6348,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2475 u40 40),(R Z7568 u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3454,(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5052 u76 76) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6769 u98 98),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u63 Z2815 63),Z3767⟩,⟨⟨Z618,Z5661,Z618,Z618⟩,⟨Z1655,Z6969,Z1655,Z1655⟩,Z3110,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z768 15),Z6024,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2199,Z7324,Z2199,Z2199⟩,(R u127 Z3256 127),(R Z4539 u112 112)⟩,⟨⟨Z1273,Z6472,Z1273,Z1273⟩,⟨(R u113 Z2533 113),(R Z7607 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3538,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4915 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1311 26),(R (R Z6549 u98 98) u108 108),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2623 113),(R (R Z7648 u98 98) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩,⟨⟨Z406,(R Z5171 u103 103),Z406,Z406⟩,⟨Z1497,Z6820,Z1497,Z1497⟩,(R u113 Z2946 113),Z3860⟩,⟨⟨Z695,(R Z5744 u120 120),Z695,Z695⟩,⟨(R u104 (R u100 Z1850 100) 104),Z7062,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u127 Z3163 127),Z4146⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6160,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2304,Z7351,Z2304,Z2304⟩,(R (R Z3316 u112 112) u120 120),Z4690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4988 u76 76) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1390,Z6664,Z1390,Z1390⟩,⟨(R u49 Z2701 49),Z7687,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661⟩,⟨⟨Z459,(R (R Z5484 u103 103) u112 112),Z459,Z459⟩,⟨Z1530,Z6838,Z1530,Z1530⟩,(R u106 Z3008 106),Z3884⟩,⟨⟨(R u15 Z728 15),(R (R Z5857 u112 112) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1960 102),Z7107,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3208,(R Z4360 u120 120)⟩,⟨⟨Z1075,Z6290,Z1075,Z1075⟩,⟨(R (R Z2370 u38 38) u42 42),Z7422,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3393,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1407 26),Z6730,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2755,(R (R Z7763 u98 98) u110 110),Z2755,Z2755⟩,Z3735⟩,⟨⟨(R u79 Z557 79),(R Z5600 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6920,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3071,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z755 79),Z5968,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2135,(R Z7134 u98 98),Z2135,Z2135⟩,(R u63 Z3238 63),Z4494⟩,⟨⟨(R u88 Z1161 88),Z6416,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2514 49),Z7576,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460,(R (R Z4805 u72 72) u103 103)⟩⟩,⟨⟨⟨Z300,(R Z5056 u76 76),Z300,Z300⟩,⟨Z1452,Z6777,Z1452,Z1452⟩,(R (R Z2855 u103 103) u120 120),Z3813⟩,⟨⟨(R u15 Z631 15),Z5696,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6973,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3119,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6052,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2237 u108 108),Z7331,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3261 127),Z4546⟩,⟨⟨(R Z1285 u90 90),(R Z6480 u110 110),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7624 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3563,(R Z4857 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19763 ok19763)
