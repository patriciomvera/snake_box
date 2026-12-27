import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s23869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 138554572243056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526963769431) (lf 891787497708224520) (lf 66526963769431) (lf 66526963769431)) (lf 1056879)) (node (node (lf 900803498022609028) (lf 1135024766928781398) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416622771) (lf 9150593980134220103758) (lf 12416622771) (lf 12416622771)) (node (lf 1892515) (lf 8707709970787567370278) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 12147957907) (lf 927825091356885016) (lf 12147957907) (lf 12147957907)) (node (lf 68723570860085) (lf 91265841004582) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250155) (lf 8560181066288524214332) (lf 16846250155) (lf 16846250155)) (lf 3490127)) (node (node (lf 10478020867438799962124) (lf 12080021548) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729259970569) (lf 14966030404) (lf 57729259970569) (lf 57729259970569)) (lf 1876149) (lf 1335363))) (node (node (node (lf 1597575) (lf 123156241842220) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 1135026961187029036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 6789167508031340363788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958111)) (node (node (lf 24740957921293) (lf 6641512492847125954576) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669491) (lf 1004393985495842824) (lf 135802102669491) (lf 135802102669491)) (node (lf 1941733) (lf 8560136020396645777450) (lf 1941733) (lf 1941733)) (lf 3162411)) (node (node (lf 5838675991) (lf 8265042148516679974936) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 1004413778987139114) (lf 16980091037) (lf 16980091037)) (node (lf 7584211023) (lf 108857825886278) (lf 7584211023) (lf 7584211023)) (lf 3342685)) (node (node (lf 221207) (lf 100067638165556) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 111057050468426) (lf 14698504331) (lf 14698504331)) (lf 9150697582724241866934) (lf 13087473688))) (node (node (node (lf 1155205) (lf 927841589735833654) (lf 1155205) (lf 1155205)) (node (lf 11745452175) (lf 8265069185507607035956) (lf 11745452175) (lf 11745452175)) (node (lf 794719) (lf 828739303424589836) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 9731956875) (lf 900799095143497744) (lf 9731956875) (lf 9731956875)) (node (lf 11511308765289750364184) (lf 122604674056200) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15503777959) (lf 97862441009202) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 31338296188937) (lf 98966515908636) (lf 31338296188937) (lf 31338296188937)) (node (lf 1663171) (lf 1062947375842844722) (lf 1663171) (lf 1663171)) (lf 1657395039200706664) (lf 3309929)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 1843407) (lf 127558314950744) (lf 1843407) (lf 1843407)) (lf 141303956185273) (lf 1134996726496591896))) (node (node (node (lf 40133852209159) (lf 963880284506996808) (lf 40133852209159) (lf 40133852209159)) (node (lf 63225878454323) (lf 9298167921729048674362) (lf 63225878454323) (lf 63225878454323)) (node (lf 843877) (lf 8560181039900245147660) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 9731956877) (lf 8264843990133075312664) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 909804096918732812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1117024664621465828) (lf 1062950674377506872) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293509)) (node (node (lf 6107144219) (lf 8043591149838238384156) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 103360469024828) (lf 127008023109831) (lf 127008023109831)) (lf 2056435) (lf 3506553)) (node (node (lf 1843361) (lf 131955220676686) (lf 1843361) (lf 1843361)) (node (lf 12470512451469747699730) (lf 765686709349597192) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2072701) (lf 1597484)))) (node (node (node (node (lf 90119) (lf 16643981379) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 900818886352863276) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 1062924286098440200) (lf 66526426882073) (lf 66526426882073)) (lf 974959)) (node (node (lf 5033517067) (lf 1135026963804553306) (lf 5033517067) (lf 5033517067)) (node (lf 12685090997) (lf 9150593984532266614870) (lf 12685090997) (lf 12685090997)) (node (lf 1990851) (lf 6936777505910978658346) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 10537345157) (lf 1080947480969183256) (lf 10537345157) (lf 10537345157)) (node (lf 33538661785629) (lf 1004413778718703654) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129722712109) (lf 1062952873400959036) (lf 62129722712109) (lf 62129722712109)) (lf 3227987)) (node (node (lf 10478164998020239958028) (lf 13825065004) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128106595147913) (lf 129757338239044) (lf 128106595147913) (lf 128106595147913)) (lf 8121147447) (lf 89619861700624))) (node (node (node (lf 1335443) (lf 963877534318641198) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 7600869301964008489006) (lf 33538124898317) (lf 33538124898317)) (node (lf 137453853434010) (lf 765688908372852748) (lf 137453853434010) (lf 137453853434010)) (lf 8658067569)) (node (node (lf 9731940491) (lf 7379400270195359711248) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418983) (lf 1004400582565707784) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 8707755008982864412714) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 10268893319) (lf 9298086838244058185752) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 1044957720505810986) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 1062960569982353482) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 86441664369572614215221262) (lf 117659824472116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663117) (lf 1044957722653294666) (lf 1663117) (lf 1663117)) (lf 66527500640313) (lf 878300893584719896))) (node (node (node (lf 4765048839) (lf 1116999922186387510) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 9298122882434240004148) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843423) (lf 7305757406889440149516) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 11745222795) (lf 7379508356586416799760) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297241) (lf 1062972116733624328) (lf 136901614297241) (lf 136901614297241)) (node (lf 66528037642313) (lf 1062947375842787378) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 84628054252200188107210760) (lf 113260167282716) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940559313576148996) (lf 1004411580903374904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974511) (lf 3285391)) (node (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 16174932169) (lf 129757338239068) (lf 16174932169) (lf 16174932169)) (lf 8389615675) (lf 89620667007004))) (node (node (node (lf 9740205143286557491204) (lf 963883580894396494) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213615283) (lf 8265105225299742343240) (lf 133603213615283) (lf 133603213615283)) (node (lf 942183) (lf 1062926485121892364) (lf 942183) (lf 942183)) (lf 3440913)) (node (node (lf 9731940489) (lf 98966247473176) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 76972190007308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117024664621449416) (lf 8707773031077955321912) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227975)) (node (node (lf 10537361555) (lf 7896107269240841109532) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 122608163717180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980582643) (lf 3375485)) (node (node (lf 6778429485) (lf 123159664394326) (lf 6778429485) (lf 6778429485)) (node (lf 65426915254355) (lf 828737102790721544) (lf 65426915254355) (lf 65426915254355)) (lf 14020102025499227422780) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 98966985670700) (lf 1106053) (lf 1106053)) (node (lf 10994736881380318601226) (lf 1008916274136809516) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 66526426767385) (lf 1044909887320686600) (lf 66526426767385) (lf 66526426767385)) (lf 2105591)) (node (node (lf 13624254603) (lf 1117015863829921888) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 9150593986731289870426) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 7453313361573549899818) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1482905) (lf 7600869289869380583448) (lf 1482905) (lf 1482905)) (node (lf 11658900734477227884572) (lf 122606687322150) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 13429788191944845590572) (lf 1044943972181000260) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424599)) (node (node (lf 10805813389) (lf 16107044908) (lf 10805813389) (lf 10805813389)) (node (lf 12175328519692063694914) (lf 122608834723910) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130791) (lf 927831143100301328))) (node (node (node (lf 872488965) (lf 927840490224205876) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 8855274923874838855732) (lf 7315234829) (lf 7315234829)) (node (lf 68725718605853) (lf 801717705391882252) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 10537279629) (lf 102264245534736) (lf 10537279629) (lf 10537279629)) (node (lf 1107986675685179542) (lf 891787499385962504) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16040927463) (lf 8707908131370195288106) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 14429642899) (lf 9298122867041077215256) (lf 14429642899) (lf 14429642899)) (node (lf 1515681) (lf 97862910771250) (lf 1515681) (lf 1515681)) (lf 16040714415) (lf 3539297)) (node (node (lf 1826977) (lf 136351522422836) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 14965997650) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848) (lf 927831143637172248))) (node (node (node (lf 13355786375) (lf 981886984287633466) (lf 13355786375) (lf 13355786375)) (node (lf 1974447) (lf 9298239976024551850036) (lf 1974447) (lf 1974447)) (node (lf 1843297) (lf 846753701934104588) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 13892968591) (lf 8264952072126085890064) (lf 13892968591) (lf 13892968591)) (node (lf 1116994424628740248) (lf 1004396184787566604) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13282196226605860044872) (lf 8560136028093227171896) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522875)) (node (node (lf 101715094462601) (lf 131951865233436) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821735768226848834) (lf 122607895248952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1974509) (lf 3457393)) (node (node (lf 10805813393) (lf 113263120072776) (lf 10805813393) (lf 10805813393)) (node (lf 1974473) (lf 6936606350433440595976) (lf 1974473) (lf 1974473)) (lf 16980599003) (lf 981874339434151964))) (node (node (node (lf 110511187370119) (lf 1080977171206242382) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 9150566955237920948296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892581) (lf 801731999043043366) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 1204243) (lf 113259898847256) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 1044912086343999500) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181262891) (lf 1062950674377670712) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 12550627475) (lf 9150485866255372320796) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 122608834625604) (lf 48933166964805) (lf 48933166964805)) (lf 16980582629) (lf 3506557)) (node (node (lf 160535408967684) (lf 123159932829786) (lf 160535408967684) (lf 160535408967684)) (node (lf 103367511432038939215151126) (lf 828737104401334280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980598973) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 113260637044780) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 1008923970718318636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 6272640659568023879692) (lf 1794139) (lf 1794139)) (lf 2056431)) (node (node (lf 13624369291) (lf 1135039058432458864) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 9298276037806919712880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 893029) (lf 8560118005998136262698) (lf 893029) (lf 893029)) (lf 3162407)) (node (node (lf 810733705035399300) (lf 9150395792063801491480) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16980091067) (lf 1004403883382341674) (lf 16980091067) (lf 16980091067)) (node (lf 16980484325) (lf 129749620555844) (lf 16980484325) (lf 16980484325)) (lf 3277145)) (node (node (lf 846764701413228684) (lf 100067235512366) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385788735498) (lf 1044943972181205062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880247) (lf 1080953530431176720))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 8265042163909842763828) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12839492374438441861148) (lf 7305739392490930634764) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105597)) (node (node (lf 1140973575) (lf 123154966773776) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136309) (lf 74773166702600) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040911047) (lf 846774591044419634) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 7896026202252887867526) (lf 9150593950447406153752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 122607492595762) (lf 581699) (lf 581699)) (lf 70926084186217) (lf 3342691)) (node (node (lf 1237135) (lf 117659958689846) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 129749620613202) (lf 16040714439) (lf 16040714439)) (lf 136905775456441) (lf 981891931351760920))) (node (node (node (lf 13355901063) (lf 1116999922454822970) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 9150548930943806783542) (lf 32439284441139) (lf 32439284441139)) (node (lf 106390194929471084095537184) (lf 76971720081420) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211529)) (node (node (lf 1224996691971784716) (lf 8265123208911926280208) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550665754) (lf 76972189843468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 101160573239352) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 101715631349897) (lf 981870486713892892) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768159698950) (lf 103360468910140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1990771) (lf 3252619)) (node (node (lf 1319065) (lf 131954818023496) (lf 1319065) (lf 1319065)) (node (lf 1974417) (lf 8707493781512778776584) (lf 1974417) (lf 1974417)) (lf 16846250203) (lf 1080953531236483100))) (node (node (node (lf 7379382255801213173892) (lf 1008923975214694486) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825639475) (lf 9298276015816687157320) (lf 3825639475) (lf 3825639475)) (node (lf 1876131) (lf 828753596807315494) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 1466515) (lf 131951596797976) (lf 1466515) (lf 1466515)) (node (lf 1126002723126591642) (lf 1004396186532397094) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906726059) (lf 103359999148092) (lf 15906726059) (lf 15906726059)) (lf 3342667)) (node (node (lf 14698373275) (lf 9150566931048665137180) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 14965948484) (lf 48933166964745) (lf 48933166964745)) (lf 16711983285) (lf 3441023)) (node (node (lf 1324114369164140550) (lf 131956428636256) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 122060220711062) (lf 7305757404690416893960) (lf 122060220711062) (lf 122060220711062)) (lf 141304224653501) (lf 14631067738))))) (node (node (node (node (node (lf 90117) (lf 16107462768) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 138555109113976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53332287348761) (lf 74772696825864) (lf 53332287348761) (lf 53332287348761)) (lf 1056863)) (node (node (lf 1138699) (lf 1008926174237950042) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 9298167932724164952142) (lf 12416622771) (lf 12416622771)) (node (lf 1990891) (lf 91265371242534) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 1253523) (lf 963853888912719896) (lf 1253523) (lf 1253523)) (node (lf 33539064438813) (lf 122606687125542) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772246187) (lf 103360267747388) (lf 15772246187) (lf 15772246187)) (lf 3539279)) (node (node (lf 10478164982626875817996) (lf 12214255660) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333745161) (lf 127550328922180) (lf 57730333745161) (lf 57730333745161)) (lf 1135043461781422260) (lf 734172510832263184))) (node (node (node (lf 1204363) (lf 123158389325868) (lf 1204363) (lf 1204363)) (node (lf 4094009387) (lf 1117015860944044076) (lf 4094009387) (lf 4094009387)) (node (lf 138003407790235) (lf 6936741460621285212172) (lf 138003407790235) (lf 138003407790235)) (lf 1153058960071049438)) (node (node (lf 9887652990688889487364) (lf 9297843639466133225488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 765686709819359240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 8707709972986590625834) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 3691175955) (lf 9150485864056349065240) (lf 3691175955) (lf 3691175955)) (node (lf 1135011022429913244) (lf 122606955675690) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7584210991) (lf 1044943972181147718) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 221199) (lf 102266661453876) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 122609103208522) (lf 120410416439435) (lf 120410416439435)) (lf 2039929) (lf 89620398571544))) (node (node (node (lf 1105927) (lf 963877534855512118) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 8855364995867386429492) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 8560117989505461846028) (lf 778331) (lf 778331)) (lf 2105585)) (node (node (lf 9731956871) (lf 1008885487811002384) (lf 9731956871) (lf 9731956871)) (node (lf 12416639157) (lf 1044909887320743944) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266164902) (lf 1062947375842623538) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178809)) (node (node (lf 48932092846089) (lf 100066027552796) (lf 48932092846089) (lf 48932092846089)) (node (lf 1459221259681833026) (lf 101159633674296) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 132507192107241) (lf 3178861)) (node (node (lf 2214830105) (lf 138550679928886) (lf 2214830105) (lf 2214830105)) (node (lf 1974479) (lf 129749620613208) (lf 1974479) (lf 1974479)) (lf 1153058410315186360) (lf 1135014318682636312))) (node (node (node (lf 13745036271621) (lf 1008916280780783688) (lf 13745036271621) (lf 13745036271621)) (node (lf 11289920813158069854226) (lf 9298276008120105762874) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 876645) (lf 8707754992490189996044) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 1187983) (lf 9297861658262689251352) (lf 1187983) (lf 1187983)) (node (lf 103916399583387) (lf 1004413776973873164) (lf 103916399583387) (lf 103916399583387)) (node (lf 1080992019110461640) (lf 891813887195267128) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342661)) (node (node (lf 3959644179) (lf 8855247889082935050268) (lf 3959644179) (lf 3959644179)) (node (lf 118211393151111) (lf 122608163635260) (lf 118211393151111) (lf 118211393151111)) (lf 1990835) (lf 3539321)) (node (node (lf 1368227) (lf 136353267253326) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 8707628889501600137224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68726792364093) (lf 11678277678)))) (node (node (node (node (lf 155655) (lf 16644595832) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 1135006070465789996) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769417) (lf 891787498916200456) (lf 66526963769417) (lf 66526963769417)) (lf 909407)) (node (node (lf 9597722763) (lf 1135026965952036954) (lf 9597722763) (lf 9597722763)) (node (lf 1515701) (lf 9298167937122211463254) (lf 1515701) (lf 1515701)) (node (lf 1990819) (lf 801734198066298922) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 1286297) (lf 1116976278525018136) (lf 1286297) (lf 1286297)) (node (lf 68723570810925) (lf 122606687240230) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129722662957) (lf 8707908141265799938108) (lf 62129722662957) (lf 62129722662957)) (lf 3277139)) (node (node (lf 10537361549) (lf 14362001452) (lf 10537361549) (lf 10537361549)) (node (lf 15638012041) (lf 909835982755938374) (lf 15638012041) (lf 15638012041)) (lf 7986667575) (lf 810737552788455440))) (node (node (node (lf 1597587) (lf 1008913530592428078) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 7896026217641687826484) (lf 59926403964941) (lf 59926403964941)) (node (lf 1126021967331803290) (lf 765688908641288204) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067553)) (node (node (lf 10537246859) (lf 9664036880) (lf 10537246859) (lf 10537246859)) (node (lf 828762948696850582) (lf 1004403881100640264) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7986798663) (lf 1044928579018358826) (lf 7986798663) (lf 7986798663)) (lf 3457327)) (node (node (lf 12282175639) (lf 8043744270026546003992) (lf 12282175639) (lf 12282175639)) (node (lf 1548473) (lf 1062972119015325738) (lf 1548473) (lf 1548473)) (node (lf 16040943791) (lf 129749620555858) (lf 16040943791) (lf 16040943791)) (lf 3473761)) (node (node (lf 1319067) (lf 119858847760436) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 1062960569982378058) (lf 15906463885) (lf 15906463885)) (lf 13872528070710259417176) (lf 878301993096364056))) (node (node (node (lf 9597689991) (lf 1135014320695902262) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 8855419039062914973748) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 7453331359479384997900) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 13892706443) (lf 7600869285471334072336) (lf 13892706443) (lf 13892706443)) (node (lf 12416622745) (lf 747674510333100044) (lf 12416622745) (lf 12416622745)) (node (lf 108807751488355205487820872) (lf 8707908135768241799218) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440955)) (node (node (lf 10330573028833030774792) (lf 117658213859356) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1459221259480481796) (lf 909828286174543928) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177961) (lf 3375473)) (node (node (lf 6509830169) (lf 131953878499386) (lf 6509830169) (lf 6509830169)) (node (lf 13893181585) (lf 1062977062656868447) (lf 13893181585) (lf 13893181585)) (lf 8255135803) (lf 810737553593761820))) (node (node (node (lf 9740205143287027277828) (lf 963883583041880142) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619585683) (lf 9150548940839411433544) (lf 102816619585683) (lf 102816619585683)) (node (lf 843843) (lf 8707908114877520871436) (lf 843843) (lf 843843)) (lf 3457297)) (node (node (lf 10805715085) (lf 100065759117336) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 122604942458892) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 101160976007224) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 10537361547) (lf 8043681221830785957916) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 1044957721713770556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2040051) (lf 3391869)) (node (node (lf 160532187676676) (lf 131955757547606) (lf 160532187676676) (lf 160532187676676)) (node (lf 48934106587159) (lf 7453313342881852227592) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672121417788) (lf 12483584058)))) (node (node (node (node (lf 1138821) (lf 102265520603180) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 1117002666804314156) (lf 102816082649227) (lf 102816082649227)) (node (lf 12691900407449987498056) (lf 1062924286098604040) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2105583)) (node (node (lf 11476787339) (lf 1117015865977405536) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258023) (lf 9298276025712291807322) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 828755795427917866) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 1286277) (lf 7896017195049270280216) (lf 1286277) (lf 1286277)) (node (lf 11658900734476825231388) (lf 1044957720237375526) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139104396091627) (lf 111056580591684) (lf 139104396091627) (lf 139104396091627)) (lf 3473751)) (node (node (lf 12684894365) (lf 16643981356) (lf 12684894365) (lf 12684894365)) (node (lf 12175256455500754599946) (lf 108858027212870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775) (lf 963859940119330832))) (node (node (node (lf 73733) (lf 963877534721294388) (lf 73733) (lf 73733)) (node (lf 59927477723149) (lf 9297996781644673400884) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 8560090967907697573900) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873)) (node (node (lf 10537246853) (lf 109960827043856) (lf 10537246853) (lf 10537246853)) (node (lf 1107986125593821334) (lf 1004411577682149384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577798375) (lf 828760192534904882) (lf 16577798375) (lf 16577798375)) (lf 3375413)) (node (node (lf 12282159239) (lf 8265123213309972791320) (lf 12282159239) (lf 12282159239)) (node (lf 2105529) (lf 122607492431922) (lf 2105529) (lf 2105529)) (lf 8855513644349823500462) (lf 3162467)) (node (node (lf 1269911) (lf 138550545711156) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 14966030418) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872528070709319761976) (lf 927848735823216664))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 1974417) (lf 7896107283534492270646) (lf 1974417) (lf 1974417)) (node (lf 70925010313305) (lf 8560136003903971360780) (lf 70925010313305) (lf 70925010313305)) (lf 3326211)) (node (node (lf 7600842263877932630150) (lf 8855247882485865283600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 801717705861644300) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860028488) (lf 8707709980683172020280) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3277117)) (node (node (lf 10805780617) (lf 136349911810076) (lf 10805780617) (lf 10805780617)) (node (lf 98530627489893313900199942) (lf 122607895281720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248952553) (lf 3482023)) (node (node (lf 1319069) (lf 117661166649416) (lf 1319069) (lf 1319069)) (node (lf 1646737) (lf 630578719186059272) (lf 1646737) (lf 1646737)) (lf 16980598971) (lf 981891931620196380))) (node (node (node (lf 110511187370117) (lf 1117005968225271886) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061900174174208146) (lf 9298140907827865796680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1925349) (lf 8707664934791293583398) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 5570453523) (lf 117657945423896) (lf 5570453523) (lf 5570453523)) (node (lf 1126003273486450858) (lf 1044957718492545036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16040960235) (lf 1062950674377703480) (lf 16040960235) (lf 16040960235)) (lf 3195211)) (node (node (lf 14698111123) (lf 9298059818845317169180) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 111057050353732) (lf 57729259987013) (lf 57729259987013)) (lf 2072825) (lf 3539325)) (node (node (lf 1315106070263595012) (lf 131956025983066) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 103367511432038939215052822) (lf 8560117987306438590472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067180221) (lf 13825761358)))) (node (node (node (node (lf 1138823) (lf 117658683621420) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 1117010363385823276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398278219) (lf 6936723446222775697420) (lf 51133398278219) (lf 51133398278219)) (lf 2056415)) (node (node (lf 13624500363) (lf 1135039060579942512) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 127558314950719) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827461) (lf 8707691958588081111082) (lf 827461) (lf 827461)) (lf 3211559)) (node (node (lf 1237015) (lf 9297969744653746339864) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 93464864260138) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135039063399416036) (lf 127550328897604) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359067)) (node (node (lf 270363) (lf 109962840309806) (lf 270363) (lf 270363)) (node (lf 14698537163) (lf 1044957722384859206) (lf 14698537163) (lf 14698537163)) (lf 16577781975) (lf 1134996725959720976))) (node (node (node (lf 565253) (lf 1135006073083625524) (lf 565253) (lf 565253)) (node (lf 11142328850567594852366) (lf 9298059832039456702516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441861148) (lf 7453313345080875483148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249018097)) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 122604673974280) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 846774592386596914) (lf 16040911015) (lf 16040911015)) (lf 3408183)) (node (node (lf 1253401) (lf 9298167903037351002136) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 122607492628530) (lf 614467) (lf 614467)) (lf 1657386792662171752) (lf 3178857)) (node (node (lf 1826967) (lf 119858981978166) (lf 1826967) (lf 1826967)) (node (lf 13893165199) (lf 129757338239058) (lf 13893165199) (lf 13893165199)) (lf 17249018089) (lf 1008895936929988632))) (node (node (node (lf 13356032135) (lf 1135009371618508858) (lf 13356032135) (lf 13356032135)) (node (lf 30240126951443) (lf 8265123229802647207990) (lf 30240126951443) (lf 30240126951443)) (node (lf 12987084341976450695200) (lf 1044912086343778316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260681)) (node (node (lf 1224996691971784712) (lf 85772107743256) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550600218) (lf 122604942295052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904835899593) (lf 101160975892536) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 828750302635278472) (lf 1008892084880769052) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118211393167559) (lf 122608163520572) (lf 118211393167559) (lf 118211393167559)) (lf 7986896947) (lf 3277175)) (node (node (lf 15100813465) (lf 136352864600136) (lf 15100813465) (lf 15100813465)) (node (lf 1080987069697294480) (lf 8707610875103090622472) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16846250171) (lf 1116982328255512604))) (node (node (node (lf 900799099506311300) (lf 1008923977362178134) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094074931) (lf 8043744299713359953998) (lf 4094074931) (lf 4094074931)) (node (lf 1925351) (lf 8707691956389057855526) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1004400584578973734) (lf 1548349) (lf 1548349)) (node (lf 16040943819) (lf 1044938474622844988) (lf 16040943819) (lf 16040943819)) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 9150593952646429409308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 6376063044) (lf 57729259986953) (lf 57729259986953)) (lf 2039989) (lf 3473791)) (node (node (lf 100617059360903) (lf 136354475212896) (lf 100617059360903) (lf 100617059360903)) (node (lf 135254830145686) (lf 846751502642413576) (lf 135254830145686) (lf 135254830145686)) (lf 16980484285) (lf 14631329882))))) (node (node (node (node (node (lf 155653) (lf 16107724912) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 900815587817930796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426882121) (lf 74772965261320) (lf 66526426882121) (lf 66526426882121)) (lf 1007735)) (node (node (lf 2885787659) (lf 1008926176385433690) (lf 2885787659) (lf 2885787659)) (node (lf 12685058227) (lf 8265123247394833252438) (lf 12685058227) (lf 12685058227)) (node (lf 1925315) (lf 91265639841830) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 1286291) (lf 981868287690637336) (lf 1286291) (lf 1286291)) (node (lf 68723570860077) (lf 1004411579695415334) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224444023324234301610) (lf 1044938474623008828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162451)) (node (node (lf 10478164998020239958042) (lf 12482723884) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15638012103) (lf 127558314950724) (lf 15638012103) (lf 15638012103)) (lf 2023543) (lf 10939924496))) (node (node (node (lf 1335435) (lf 131952334995500) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 1135030259721961516) (lf 3020251149) (lf 3020251149)) (node (lf 137453853434058) (lf 765688907030675468) (lf 137453853434058) (lf 137453853434058)) (lf 2105473)) (node (node (lf 9887652997285959254020) (lf 85771570872336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802102669479) (lf 1004396184519131144) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986815079) (lf 93464394498090) (lf 7986815079) (lf 7986815079)) (lf 3326251)) (node (node (lf 5838921751) (lf 9298059816646293913624) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 122606955724842) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 1062958370959065158) (lf 7449731119) (lf 7449731119)) (lf 3375457)) (node (node (lf 188431) (lf 109963242962996) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 111057050501194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528440295513) (lf 107212584615960))) (node (node (node (lf 2617319431) (lf 1008906383028650038) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 9298086853637220974644) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 8707691942095406694412) (lf 778327) (lf 778327)) (lf 2105569)) (node (node (lf 11745239183) (lf 6641611572038928285712) (lf 11745239183) (lf 11745239183)) (node (lf 12416639129) (lf 1044957718224109576) (lf 12416639129) (lf 12416639129)) (node (lf 1908841) (lf 8707755013380910923826) (lf 1908841) (lf 1908841)) (lf 3211577)) (node (node (lf 10330573015638421454856) (lf 102265050841116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1459205866317692932) (lf 122607895085112) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16175194349) (lf 3244397)) (node (node (lf 2214830097) (lf 109963645616186) (lf 2214830097) (lf 2214830097)) (node (lf 1695889) (lf 129757338239064) (lf 1695889) (lf 1695889)) (lf 2056315) (lf 10940022812))) (node (node (node (lf 40133852274697) (lf 1117002671837872200) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920815357093109778) (lf 8265069196502723313736) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 942181) (lf 1044912086343942156) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 88520417976457) (lf 10200907800) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393259) (lf 76972189958156) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117020816129425608) (lf 8560181064089500958776) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)) (node (node (lf 3959644171) (lf 9297969746852769595420) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489772093634) (lf 122608163684412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577880243) (lf 3187075)) (node (node (lf 1400995) (lf 138552290541646) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 801715506368626696) (lf 1761367) (lf 1761367)) (lf 14020102025499227553884) (lf 12080930868)))) (node (node (node (node (lf 155659) (lf 16912769148) (lf 155659) (lf 155659)) (node (lf 10994736874783114616842) (lf 927851479636181036) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 53332287234073) (lf 891787499184635912) (lf 53332287234073) (lf 53332287234073)) (lf 115457138689183988937637950)) (node (node (lf 10403029131) (lf 1080987066810892384) (lf 10403029131) (lf 10403029131)) (node (lf 1548469) (lf 9298276023513268551766) (lf 1548469) (lf 1548469)) (node (lf 8929278100447367282850) (lf 6936804527508742930474) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 12147957893) (lf 7379481339386699038744) (lf 12147957893) (lf 12147957893)) (node (lf 68723570810909) (lf 91265841168422) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930605) (lf 108857557303364) (lf 68727060930605) (lf 68727060930605)) (lf 3342675)) (node (node (lf 12684861595) (lf 14630469676) (lf 12684861595) (lf 12684861595)) (node (lf 127556839325832) (lf 1004413780866187334) (lf 127556839325832) (lf 127556839325832)) (lf 113038991888536552793096246) (lf 819744752043212816))) (node (node (node (lf 7158066364012550996100) (lf 1116999921649516590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 7600896326860307644468) (lf 4094009357) (lf 4094009357)) (node (lf 68725987057755) (lf 8560054939110678544396) (lf 68725987057755) (lf 68725987057755)) (lf 8658034801)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675685277862) (lf 74773166587912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7986798631) (lf 1062942977796276266) (lf 7986798631) (lf 7986798631)) (lf 3506479)) (node (node (lf 14429659287) (lf 8265105198911463276568) (lf 14429659287) (lf 14429659287)) (node (lf 1548449) (lf 1004403883919212594) (lf 1548449) (lf 1548449)) (node (lf 16040911055) (lf 127550328897624) (lf 16040911055) (lf 16040911055)) (lf 3490145)) (node (node (lf 1319063) (lf 123157382692916) (lf 1319063) (lf 1319063)) (node (lf 1941645) (lf 1062972121162809418) (lf 1941645) (lf 1941645)) (lf 13872528070710259286072) (lf 878304192119652376))) (node (node (node (lf 10134560903) (lf 927843788759089210) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 9298140896832749518900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827031) (lf 846753701263015948) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 11745222791) (lf 7896017190651223769104) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 1004393985764278284) (lf 16711622837) (lf 16711622837)) (node (lf 13282160193960349040712) (lf 846777889579302968) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473723)) (node (node (lf 10268893321) (lf 119857237147676) (lf 10268893321) (lf 10268893321)) (node (lf 1630279) (lf 1004413779926663224) (lf 1630279) (lf 1630279)) (lf 16175177961) (lf 3408241)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 16175079631) (lf 1062977070374420584) (lf 16175079631) (lf 16175079631)) (lf 16980599027) (lf 837759151358033948))) (node (node (node (lf 84122371432583) (lf 1008919577168183374) (lf 84122371432583) (lf 84122371432583)) (node (lf 6863008549520194945170) (lf 9298122893429356281928) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942187) (lf 8707628905994274553894) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 1187981) (lf 102264782405656) (lf 1187981) (lf 1187981)) (node (lf 138001260109979) (lf 76972190040076) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742795) (lf 1062950674377621560) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 12550643867) (lf 8265042150715703230492) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 1062952873400983612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712097973) (lf 3416479)) (node (node (lf 160535408967724) (lf 136353804124246) (lf 160535408967724) (lf 160535408967724)) (node (lf 65426915254343) (lf 828737103730245640) (lf 65426915254343) (lf 65426915254343)) (lf 14020102025498287898684) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 109962102112300) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 1135017065582231596) (lf 129204361715851) (lf 129204361715851)) (node (lf 12691792317210438467608) (lf 1044909887320719368) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2105567)) (node (node (lf 13624270987) (lf 1135030262339436640) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 9298240000213807661152) (lf 65424633258007) (lf 65424633258007)) (node (lf 860261) (lf 828755795830571050) (lf 860261) (lf 860261)) (lf 3309861)) (node (node (lf 1482909) (lf 8043591147639215128600) (lf 1482909) (lf 1482909)) (node (lf 12685107381) (lf 1062972118746890278) (lf 12685107381) (lf 12685107381)) (node (lf 16980484331) (lf 6174736452) (lf 16980484331) (lf 16980484331)) (lf 3178841)) (node (node (lf 103914654638221) (lf 16912449580) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328513094792527882) (lf 122608834773062) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130743) (lf 981874338628845584))) (node (node (node (lf 4630585349) (lf 981891933230809140) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 7896107282434980642868) (lf 1433647) (lf 1433647)) (node (lf 1567320846489067610) (lf 6936804511016068513804) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249050865)) (node (node (lf 702640716170477700) (lf 113259361976336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 909801897895477256) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 828760193877082162) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 14429642887) (lf 9150566928849641881624) (lf 14429642887) (lf 14429642887)) (node (lf 140750106329248) (lf 1004411580500721714) (lf 140750106329248) (lf 140750106329248)) (lf 1974385) (lf 3260771)) (node (node (lf 1269903) (lf 109963377180726) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339913230) (lf 127550328922194) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130793) (lf 963859940656201752))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 8265042165009354391606) (lf 16107552912) (lf 16107552912)) (node (lf 53332555800609) (lf 8707709956493916209164) (lf 53332555800609) (lf 53332555800609)) (lf 3350935)) (node (node (lf 1187857) (lf 9297969740255699828752) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 1004400582834143244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136905372803303) (lf 891813885987291192) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 12416458905) (lf 138548935098396) (lf 12416458905) (lf 12416458905)) (node (lf 98531217785703672605851654) (lf 1044957721445335096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974505) (lf 3506545)) (node (node (lf 15100813469) (lf 119860189937736) (lf 15100813469) (lf 15100813469)) (node (lf 1974497) (lf 630578720528236552) (lf 1974497) (lf 1974497)) (lf 16846315739) (lf 1008895937198424092))) (node (node (node (lf 110511187435657) (lf 1117005970372755534) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061901273685835922) (lf 9150593976835685220424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 828753595465138214) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 1237139) (lf 119856968712216) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 1062926485121916940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846266603) (lf 8707908139066776682552) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 12550627467) (lf 8265105201110486532124) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 122609103093828) (lf 40136939708425) (lf 40136939708425)) (lf 16980582581) (lf 3359103)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (node (lf 135804116066455) (lf 8707691939896383438856) (lf 135804116066455) (lf 135804116066455)) (lf 17249050861) (lf 13826023502)))) (node (node (node (node (lf 1204359) (lf 117660831105068) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 1135024762163740716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626206978131) (lf 747674509863337996) (lf 67626206978131) (lf 67626206978131)) (lf 2023663)) (node (node (lf 7453250302387237781643) (lf 1135043456478969976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 630578720997998600) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 846770192997908522) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 1677910035) (lf 7896107267041817853976) (lf 1677910035) (lf 1677910035)) (node (lf 12685058205) (lf 122606955561002) (lf 12685058205) (lf 12685058205)) (node (lf 1957999) (lf 129749620588612) (lf 1957999) (lf 1957999)) (lf 3391835)) (node (node (lf 270351) (lf 131953073193006) (lf 270351) (lf 270351)) (node (lf 13893197963) (lf 1062972120894373958) (lf 13893197963) (lf 13893197963)) (lf 16577781943) (lf 734172511369134104))) (node (node (node (lf 9463472261) (lf 1135006070465912884) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 7896134304032744914996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846489067548) (lf 828739302753501196) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 17249018081)) (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (node (lf 66524279119897) (lf 74773166751752) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781959) (lf 846774592655032370) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 31337759301641) (lf 9298239960631389061144) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 1044932977064927282) (lf 680003) (lf 680003)) (lf 1657395039200723052) (lf 3211625)) (node (node (lf 1826959) (lf 123157516910646) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 14966030424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17249018041) (lf 1008913529116033048))) (node (node (node (lf 7305658333200028598407) (lf 1135014320964337722) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225610018867) (lf 9150593966940080570422) (lf 63225610018867) (lf 63225610018867)) (node (lf 12987084341976450662432) (lf 1062926485121695756) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293449)) (node (node (lf 1224996691971768328) (lf 7895909108658213191704) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648939) (lf 891789698409218060) (lf 103916399648939) (lf 103916399648939)) (node (lf 136905372803273) (lf 101161244327992) (lf 136905372803273) (lf 136905372803273)) (lf 3227973)) (node (node (lf 1269787) (lf 1134992876326191132) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 1004411581171810364) (lf 127008023060679) (lf 127008023060679)) (lf 7718199347) (lf 3424633)) (node (node (lf 1319057) (lf 138551887888456) (lf 1319057) (lf 1319057)) (node (lf 12470512453668972421186) (lf 6789167505832317108232) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846119099) (lf 1135014318951071772))) (node (node (node (lf 900803497552822404) (lf 1080981569252753494) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094107701) (lf 8265105228598277226574) (lf 4094107701) (lf 4094107701)) (node (lf 1990887) (lf 846767993974652966) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 1004403883113906214) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943787) (lf 1062952873400762428) (lf 16040943787) (lf 16040943787)) (lf 3440975)) (node (node (lf 1286173) (lf 9298275991627431346204) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 14965997636) (lf 57730333745221) (lf 57730333745221)) (lf 2072805) (lf 3506559)) (node (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568553853078) (lf 8560136001704948105224) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153060609606910140) (lf 15033720928))))) (node (node (node (node (node (lf 548869) (lf 16644333688) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 837768490630152236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106505241) (lf 1044909887320522760) (lf 48934106505241) (lf 48934106505241)) (lf 1007727)) (node (node (lf 5033271307) (lf 1117012567442522202) (lf 5033271307) (lf 5033271307)) (node (lf 1482931) (lf 9150566962934502342742) (lf 1482931) (lf 1482931)) (node (lf 1925283) (lf 1062940778773020710) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 1482899) (lf 1008889885857513496) (lf 1482899) (lf 1482899)) (node (lf 68723570860061) (lf 909818390569893926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941613) (lf 1062952873400926268) (lf 1941613) (lf 1941613)) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 13422362668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 129749620613188) (lf 13490512009) (lf 13490512009)) (lf 8121147479) (lf 13087408144))) (node (node (node (lf 1597579) (lf 138549404860460) (lf 1597579) (lf 1597579)) (node (lf 7315234859) (lf 1135043453861691436) (lf 7315234859) (lf 7315234859)) (node (lf 122060489179290) (lf 7305676342096147333132) (lf 122060489179290) (lf 122060489179290)) (lf 8658067577)) (node (node (lf 86321394720907) (lf 6641530507245635469328) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 801715506838388744) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274567) (lf 1062942977796112426) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 10268893331) (lf 8265069170114444247064) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 122606955757610) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 1044943972181180486) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 778255) (lf 113261777895476) (lf 778255) (lf 778255)) (node (lf 1941707) (lf 122609103241290) (lf 1941707) (lf 1941707)) (lf 70926621024345) (lf 878297595049787416))) (node (node (node (lf 4764803079) (lf 1008913531129298998) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 8265105214304626065460) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 846753700323491852) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 13892722831) (lf 6862999522521609830416) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 1062924286098661384) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642343) (lf 97862709608498) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 10330573028833030774806) (lf 109961632350236) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11953940559313576148996) (lf 891813887665029176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194345) (lf 3342701)) (node (node (lf 6509830173) (lf 119859250413626) (lf 6509830173) (lf 6509830173)) (node (lf 15101190345) (lf 127558314950748) (lf 15101190345) (lf 15101190345)) (lf 8389615707) (lf 13087506460))) (node (node (node (lf 9740205138888510980100) (lf 1135017070347386952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 8043744296414825070664) (lf 102816619602099) (lf 102816619602099)) (node (lf 876647) (lf 1062926485121859596) (lf 876647) (lf 876647)) (lf 3408145)) (node (node (lf 9731940489) (lf 95667712540696) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393243) (lf 122604942409740) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117024664621465800) (lf 8707755016679445807160) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211591)) (node (node (lf 6107389979) (lf 9150422815860589019164) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 103360469106748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846315699) (lf 3219847)) (node (node (lf 1466531) (lf 119861129461846) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 8707664918298619166728) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025499227553852) (lf 13087703092)))) (node (node (node (node (lf 9518817189505810874372) (lf 16913031292) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10994736881380184383498) (lf 963880277192015916) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 66526963769369) (lf 8560181037701221892104) (lf 66526963769369) (lf 66526963769369)) (lf 2105595)) (node (node (lf 11476770955) (lf 1080987068958376032) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 8855446081551400173658) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 828755794488393770) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1253509) (lf 7379508360984463310872) (lf 1253509) (lf 1253509)) (node (lf 68723570745373) (lf 122606687289382) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429734148749317144620) (lf 108857825738820) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359063)) (node (node (lf 103914386186381) (lf 15033172012) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 108858027163718) (lf 1663051) (lf 1663051)) (lf 16712130803) (lf 837759150552727568))) (node (node (node (lf 1089541) (lf 837768497676632116) (lf 1089541) (lf 1089541)) (node (lf 7315365933) (lf 8043618184630142189620) (lf 7315365933) (lf 7315365933)) (node (lf 53332555816989) (lf 8707628891700623392780) (lf 53332555816989) (lf 53332555816989)) (lf 8658034785)) (node (node (lf 9731940485) (lf 100065222246416) (lf 9731940485) (lf 9731940485)) (node (lf 1107986675685277846) (lf 122604673859592) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6912794663) (lf 1062942977796309034) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 12282159251) (lf 9150548914451132366872) (lf 12282159251) (lf 12282159251)) (node (lf 2105533) (lf 1004406082942500914) (lf 2105533) (lf 2105533)) (node (lf 16040911023) (lf 1062977062656868440) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 1319055) (lf 131953475846196) (lf 1319055) (lf 1319055)) (node (lf 15839346828) (lf 6376063058) (lf 15839346828) (lf 15839346828)) (lf 13872496543862660726840) (lf 900827138058944536))) (node (node (node (lf 11208302727) (lf 963877535123947578) (lf 11208302727) (lf 11208302727)) (node (lf 1433745) (lf 9298167918430513791028) (lf 1433745) (lf 1433745)) (node (lf 1827023) (lf 846753701665669132) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 13892706439) (lf 8043591143241168617488) (lf 13892706439) (lf 13892706439)) (node (lf 16711622809) (lf 765688908842614796) (lf 16711622809) (lf 16711622809)) (node (lf 13282196222757368004680) (lf 846777890921480248) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506491)) (node (node (lf 12416393367) (lf 123155772080156) (lf 12416393367) (lf 12416393367)) (node (lf 47834058006599) (lf 122607895199800) (lf 47834058006599) (lf 47834058006599)) (lf 17248952557) (lf 3441009)) (node (node (lf 10805813401) (lf 138550948364346) (lf 10805813401) (lf 10805813401)) (node (lf 1843401) (lf 6272523563778688778248) (lf 1843401) (lf 1843401)) (lf 16980599019) (lf 963877533110681628))) (node (node (node (lf 110510650499207) (lf 1008919579315667022) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273753084066) (lf 8265123239698251857992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13060808272824844976194) (lf 801731997700866086) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3522833)) (node (node (lf 1187977) (lf 109961363914776) (lf 1187977) (lf 1187977)) (node (lf 138001260044443) (lf 122604942491660) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742763) (lf 1044936275599753272) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 14698127515) (lf 8855337961075482624028) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 108858027065412) (lf 1646665) (lf 1646665)) (lf 2072819) (lf 3441021)) (node (node (lf 160535408902148) (lf 138552827412566) (lf 160535408902148) (lf 160535408902148)) (node (lf 48934106488855) (lf 828737104132898824) (lf 48934106488855) (lf 48934106488855)) (lf 16980599021) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 109964249595948) (lf 1335429) (lf 1335429)) (node (lf 129205167022219) (lf 1008919572671741996) (lf 129205167022219) (lf 129205167022219)) (node (lf 12691900403601495359512) (lf 8707908112678497615880) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056439)) (node (node (lf 11476885643) (lf 1135030264486920288) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9298276029010826690656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 828755796099006506) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 1482885) (lf 8264952076524132401176) (lf 1482885) (lf 1482885)) (node (lf 12685107357) (lf 1004400584847409194) (lf 12685107357) (lf 12685107357)) (node (lf 16980517101) (lf 127550328864836) (lf 16980517101) (lf 16980517101)) (lf 3211609)) (node (node (lf 12684861581) (lf 98967723868206) (lf 12684861581) (lf 12684861581)) (node (lf 12175328519691862294538) (lf 122608834805830) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880279) (lf 1008895936393117712))) (node (node (node (lf 106501) (lf 1008905283517022260) (lf 106501) (lf 106501)) (node (lf 11142112669538808283150) (lf 8043681235024925491252) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1567305453124927516) (lf 828739301813977100) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 17249050849)) (node (node (lf 1140973579) (lf 119856431841296) (lf 1140973579) (lf 1140973579)) (node (lf 31339772813337) (lf 1004413776705437704) (lf 31339772813337) (lf 31339772813337)) (node (lf 15638257831) (lf 8707691962986127622194) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 14429905047) (lf 9298140881439586730008) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 122607492546610) (lf 565315) (lf 565315)) (lf 62129856946281) (lf 3309923)) (node (node (lf 1826971) (lf 113261912113206) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 127558314950738) (lf 13893198023) (lf 13893198023)) (lf 16712130745) (lf 963877532842246168))) (node (node (node (lf 11208417415) (lf 1080966176089964602) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 8265069186607118663734) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517664) (lf 891789696731480076) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178761)) (node (node (lf 1224988445433233416) (lf 8265069165716397735952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665770) (lf 1004403881369075724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904835915977) (lf 909828284765208632) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 12416393353) (lf 810733698323677212) (lf 12416393353) (lf 12416393353)) (node (lf 98531217821732469624815622) (lf 1062972119954849848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2105585) (lf 3539313)) (node (node (lf 10805780625) (lf 123158724870216) (lf 10805780625) (lf 10805780625)) (node (lf 1843345) (lf 8559919828922833928200) (lf 1843345) (lf 1843345)) (lf 16846315707) (lf 1008913529384468508))) (node (node (node (lf 684626317392527492) (lf 981902379597906006) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1482805) (lf 9298167929425630068808) (lf 1482805) (lf 1482805)) (node (lf 1876163) (lf 7305739406784581795878) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 1126003273486385306) (lf 1062972117002059788) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15906726091) (lf 891816085010546748) (lf 15906726091) (lf 15906726091)) (lf 3260747)) (node (node (lf 14698111115) (lf 8265123215508996046876) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 6376013892) (lf 57730333745223) (lf 57730333745223)) (lf 2040037) (lf 3383707)) (node (node (lf 1324114368627269638) (lf 138553095848026) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 135254830145734) (lf 846751501300236296) (lf 135254830145734) (lf 135254830145734)) (lf 17249050813) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 119857706909740) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 1008926169741606956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398278171) (lf 8707610877302113878028) (lf 51133398278171) (lf 51133398278171)) (lf 2023647)) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 1004379691844468744) (lf 101717107957911) (lf 101717107957911)) (node (lf 1908965) (lf 846770194340085802) (lf 1908965) (lf 1908965)) (lf 3326247)) (node (node (lf 3691192343) (lf 8043681219631762702360) (lf 3691192343) (lf 3691192343)) (node (lf 16980091061) (lf 1004411579963850794) (lf 16980091061) (lf 16980091061)) (node (lf 7584211051) (lf 1062977062656868420) (lf 7584211051) (lf 7584211051)) (lf 3277149)) (node (node (lf 778273) (lf 136351119769646) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 111057050419274) (lf 15772377291) (lf 15772377291)) (lf 16577650871) (lf 10939990040))) (node (node (node (lf 1122437) (lf 1135014320561684532) (lf 1122437) (lf 1122437)) (node (lf 11745452199) (lf 8043708256622689763380) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 828739303156154380) (lf 1826911) (lf 1826911)) (lf 2105593)) (node (node (lf 5301985295) (lf 138548129792016) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058262908980) (lf 122604674023432) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16577781927) (lf 8707709977384637136946) (lf 16577781927) (lf 16577781927)) (lf 3473719)) (node (node (lf 48929945346057) (lf 10469343260) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630403) (lf 1044957721042681906) (lf 1630403) (lf 1630403)) (lf 1657395039200723048) (lf 3228009)) (node (node (lf 999887088542466190) (lf 131953610063926) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1695945) (lf 127550328922200) (lf 1695945) (lf 1695945)) (lf 16712016057) (lf 1116999920173121560))) (node (node (node (lf 1122313) (lf 927851485340483656) (lf 1122313) (lf 1122313)) (node (lf 32439150206995) (lf 8265069188806141919290) (lf 32439150206995) (lf 32439150206995)) (node (lf 140752589668512) (lf 891789697939456012) (lf 140752589668512) (lf 140752589668512)) (lf 3326217)) (node (node (lf 9731956877) (lf 8043483061248158040088) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 1004411577950584844) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150666052579048063176) (lf 1044936275599589432) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 3959660571) (lf 7379508363183486566428) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 1004413780195098684) (lf 118210990497927) (lf 118210990497927)) (lf 2023667) (lf 3449251)) (node (node (lf 15100813457) (lf 123159127523406) (lf 15100813457) (lf 15100813457)) (node (lf 12470404365078690807826) (lf 6936741458422261956616) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9298289549712696230074) (lf 1335340))) (node (node (node (lf 900803498022609030) (lf 1117010368419266646) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1387141674337476658) (lf 8265123242996786741326) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1892547) (lf 846767995316830246) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 10537345171) (lf 900803493190008856) (lf 10537345171) (lf 10537345171)) (node (lf 33539064504349) (lf 1004406082137194534) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250187) (lf 891816086218522684) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 51131384569869) (lf 11677319212) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 6376095812) (lf 48933166948361) (lf 48933166948361)) (lf 2072757) (lf 3539327)) (node (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (node (lf 53332287348809) (lf 8707709954294892953608) (lf 53332287348809) (lf 53332287348809)) (lf 1056887) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p23869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e36a800e8d2f1b5434b46638daa198a32fc6d50cbd198639186608ea31d4c3a846ff8ea61bfa355c7530d551ade3af86b68e231d7c38847498eda1daa38ec76d0e391b263b686c88d6b1db435a47338eee1cca329c7770ca51c6e3bb871a8e1f1ddc38746fb8eee1bea363c7770d8d1ae63bb86b88b1b1d242c6471f8e921c7a38cc7490e311b4e3a486d28deb1d6437a47178ece1c5a362c7670d891a2e3b2868a8e0b1d94382460d8ef618323adc77f0c191cde3be860c8e6b1de430647338eea18322c6c75b0b1911be39a846e8d171ccc23746898e6e11ba0d4c68903511a1e34381a88d071a2c0d446538d0606a2007c653001d1936326800e8c93192400742d5864a0b5216cc32505b10b6e19282da87e311141f843f3888a0fca1dac44707690e4e19d8392872f0cec1cb439186760e421f1c33d07c51166220845888af110422b4dff83ca37fa6ebc1e31bad36ee2268dba8e730b2c39c4e11839a368a6bbc4991aed07560ea845e9b0b0c946c24d7d867235f21dec44f077908660f28218843b079410e421b83ca086a212c44b08490e961a083a49a73079c69c420783c6081a101c1e30405087e0f2821e84db079c136427183ce09c2100c1e304010dae19f836a87fb11341fe43fb889a0fea13ac1e704e909be0f3826e84e7079c139422183ca08821b6c33f06d90da619f836886cb0cfc1b24367867e0d9a1fbc44d07ed0fe622683f88853112c21444278896109a215c44b085537ee19f8dfa9bf30b246fc4dcb83ca372a6afc44d1abd383e01f8ddb0231383624f85829c17051c704c7290ce71d7c3394e079a76081c25b838c8d0b1a140d44e05893e1384701c47d0b051af63af86bc9c03014c0df4dff8482024c10e4dfd809e016c1c6424b8c46092c0df4dfb80b613041b640cd819a03240164349866e0d226fcc5951bef04ac1574df582be06126f9c1c71be31cc40c286818dae1a026f7c5d305e51176220845c9bdb12dc2724deb8a52149c2464de982560aaa6f3c7290ebb1d7c3ae4de5896e13826f1c04f007e01da6f0c44d0b360d741fe4ddf80820202352c6d50d49377600c802100ed376e00e80769bb309d4016821302ea0bda6ebc04f040d375625f84bb0c45374e2e982f49b0318d46c04dd18c720cd232ec7230cb9373e0eb815a9a9b078c25b82028e73076418f83348d4f353435344ad895a156c149846f03f2195439c4dcd82da06626e5c5030136087a6e4c6270bd1371e24984ce9b8b14bc295848c9b8702141074d23871a0ee41b64d0d9a46345c1bd8d0c8d4308ac3504d379a6e0e32691c38106ea348a534c41114d137062048403080e29d26dfc38109260d226dec6170c1e170a6ddc12d07f536e601c834b892e0d2a350c49709de0cdc04280390d411b8639186e09b6f06ac0d9815a9b6b154c2a386229b6712842fd85828bbf11ec23e85de9a77130469d4db18c32185c0fe82b3037209326d7c64503c20cd26d6c42f11e936ae31c85fc9b53148c19480bb0475369e3b5876d0e993696291850d0a79368e220863108b5368624c84ef010a35dc106870b0d19367e2e686330c45170619f844f089a0db22dcc5b90b82188a358c7650d610a5e19382968cb3196436d4347806a0d1a6cec44d1a7e00b40b481be9b371ddc3534d998e4e19ee3b6867a9b2f07646cac12d02b5364e29f8d919a9a1bea2e6c5cf0b9a1232102c1e3040934ee0f18d3a9b1f127c2b984e09b1b127c2df84e09b1717442fe472d8e5e1cb26c4c04101ea00b26c3c12b03b20b140ad4d858b96059c16c4d838bb63606293862288bf112422f4d7f892a07c26bec4af00920d5a6bdc0670d331a3c32cc7670cb1191e323869903ed35e63a2869086870cdc1a14d77806e08c40f94d7589da143a6b9c337069535be277822b0a1d35ae05a818b032206fa3a2c7590e8935a629a8254832b065407280b4891f35ac66d803b091e07bc6b48cdb00761284678848f08f211dc2398b510462089c1178c3f192a333c10e824103e209dc020819701ee02d409381d701ce056a6b4ccdb00760cdc2478d69068e0dbc6b74d69894233c46b48cdb0076123c328c6e10ca21a540f74d6b8d2a19443708cdb007635aa350c20f0d42191c36c834a9ae3167c09b82ae9adf35bc24f8cee9adf006c009838117de35b6077807a9ac702346b14d6b866e123c1a546f18de21d9436c4d69844e08c464a808f187d359e01c82251acb126c0f74d638036004c04580e900f235860a9814d037d357e2cf813707f535762da85bb0c45356e2d887618cea1cbc3b04081811e02d203fc081002201fa6accd5702aa04626abc0f5037e053c08c4d5589da14426a9c5db05e5354624685330ac2188a07bc119004603d407580b481eb03dc07a81be9a93352434c4d35889e14c41de469f83ce0a1c69a46558caa1a7a6a7c69d0ddb1c8c3764d4d8eee1d2a6a5c7650de11b9632386e49a931d9439d470b8eca1a82327c64f0e151cf625383548c97192c39e46e78c961b9a34dc7670d35351e2aa84e29a8b1d9434c4007800e00141f04d4381ba3506395866b8ea619aa69fc131026a00b269ec133025e00b2093c129024e00b269dc05b040d34e614080f904e134de1b583bf06d934d607c856304e134ce0d681b3033134c60d781b50331302e1b9838106fa302a1a2c3370689) (q (ReplayFast.packedGroup 6 0x193c3754e83892a3a0c6bf46998d3207ba79dc447017e06a279cc6e70c913cde0a180689e6b021c34a866101493cce25383509e6301441b54f2f811213c41cb4f2d8dc235ca33ac6c10cea051a795c0ef00f13ca6357875a9e4f02140524f25811e0862791c37b094e3c8602383569e3f0dcc2538dc69e3b00ec1a24f1b8aba03cc1f04f19922a10b448d4f179a823bf278ac3250b921cca75ec03b0ca20d0a745c5671d1517ae2e485ea9d1b15bc2be8dc48e27161c20285aa8e1f02fc74645e59d7a17921d9c1cd017a0ecc22e46ff816207440cc4601817a1c4c38786ff0e4a0ed43008efc9e270df46e34f11808a00d4034865906893c3e090862f1e1b072c785c1470ce61ca422e4f0982f217742144ec18c563b02783c1cb00ca052a061c0c1018600b231ec63d03a93c160af85c905b13c0e2ce82b29e0318ac216845a9dff18f422f4e99839a3a6277ec1cd08b93bee2c5812505313be635e86ca9def23f428688f89b8335ac2f64773860e1dca6c4c5210a792a2604781e51b1124e65348939124210144964a699b8229a4544492f944628442088906923b24bc48e4a219dea2884217895c9deb10b42198958951b372c0f2842b012e05cc10f848500592a1e2648a0294db2a1c536840114e210b453c4a6d92d210cc5364a8788160ffc543842d151924be206892e9de714342f64e6183963982471c42d11c536062e38d80923b3bc4535840f12393bc62008403124524be20583ff125d3bbe2c385ac9ddb18bc0e5840f1cc13bae0b681be9dd305bc1cf842a9d2b019474a4eb9824a3ae2754cea906913b9e27c821c9dcb059c771c6c705b53a460b68dd289d31ccc74844e789ce11c42744ee1817a0714739ce731dbf350406c4d9d8c6207346ce42618206043c016425f84c2097c326864f07c51a1e34380d89dbb00f405a4dd99bb206023bfc441080604843bf845c9db712842c14ed9808a07e20a4c06502913b5e280821e9dab070c0c24ed3838e39ca768c5c70bd53ab675681849d9f00fc03c4e1b8176386c39e43b387663b3637f872a9d9709646c24ec984b20b62763c0f904d93b1609b83fc9d8704b41fe4ec188b235ac2f44ebf839236726c0c62b1b013af66b5845a9d6f3adc30b84289d770d042134eb98b160a5a75bc42707f60e8469f4eb582ee10aa759c01d023139a605087748dfb39a437e4eb19c32036a757c681030d3ab633f86ce8ee7057c2e48773030d38ce2868e329d57010405a4e63856e398a754c4cf1d4f192c36d4ea5807e1df40164ea382ae00fc750c77d00ed3a7e6b584589d3b12f41b54e4d843a08642818e4c9d371c44394471d8e3a1c9a74cc0bd01b13a5e72f83489b3b148405e877484d71c9422e41fb83f609ac01640ad815a3672738c15f1ce11a9e353853c82d305a40b5802c9ce30c1c7384e95823e0522749c16f03311a1e33586869d231d2c29e414b88ba38240a54e858a4602ec392872b1b3619ac3a88da91d0a0362747c5970c453a3629283b29d1715943114e898a4a08ea743c1d31b993a16115853c9d07133c740c64b0d1d39fe214861707f539f605d85230ee939ee70c80d89cf302ec06c4e778c2e36aa73ac61d049939ce219862b08b539c62e482da9cdf13e410d4e6d8b1a11ba084c10901fe00b2735c20b05b539a638883f29ccf019406d4e259c4a14f2732c507075d398e0e68065081a398622e8e09029139660508e589cbf1a5c3714e5d80ca103406e8e5b9a82117272cc0bb041603646d48e579b36199272ac0bf0769394e28687749ca310cc717c1c701423844717872b034619ac06c4e4f87fe0d3c2c5812507e538b62908e2c9c9b05e421547738bd61a0634087729c97059c2e582da9c9330a41188cac9c8f04ac1584e45809e08126c0cd8108b5390e25b82049c8305bc2154e3f8a420eca71ec4c106d538ee2e384209c5f071c7174e398a4238de71883b29c6718a47198e109c47172439e852304161d2c6cd86c71c4608ea71ac39b0a8305e42ee842a8a771504300853a9c671c9c39587490ea217ac303853c9c630e3c1d74e2f9c2236640c34e2d817a0eca715c66b01b538a631885211c4a14fa713c521069e0ed2712ce1d08b9388e0d182da9c431df403d4e1f88b6387639687549c371db406d4e198df6199270bc0ef00fd3856292823c9c2712dc6eb4e078eda14fa6ecc0dd0cfb19ac33e4dbf8c9e1b7a6d2c1b902b5368622c8d818bd635ae3a487269a87350406d46898dc21a223bfc6530e491df6025804d037d1dee24e84e08ef3350c708477783521cda3bac0d90a7a1db633787568ed700f405a8767803601da3b2c35b07f91cc605e80da8da31b44398475f83ce376207bc04101ed1d660208d6a8ea7078c703473d8c523692397c0351b7d1c8e2e78d8086970cdc1a54701846236821a3c337068d1b5e19c873c832b00f40ca423b865208ea1ccc33b0731116e220845a86a30ce41a8435786720d5a14cc327053108f6194823c846f0ca411b439586760e5214dc32705350b5e19282d684730ca411c43e1867a0f821a9c33906a50d5619c835486b30ce41ac43dd867a0f721efc33d07bd108622184208767111c1d946838dae1a0a368c6d70da11abe36b86ae8cef1b5c33b466f8dae19ba0d4c72f035119fe397867e8dab1cbc380466d8e5e19b233ac72f0ce9) (ReplayFast.packedGroup 6 0x186c0db8b1d16422c8c5928b27092600e420d837d1ae61b6437186db0dba352c38286630c961d147b08f6f0e12119c58b8b2b0ac603e4143827305ee36cc2d18dc687c7027c1f183ae8e13021c27683970462021c7af43e389f212841f4870907c6027c0d881b7089606644828b7916ea2e045ad841b02fe2562482c037092a35cc328c037092a194220ec29d0d3d0f8e01b8495089a113c11688dd16b62da45b28b6316be106c6b986d91a8a352c3828f611ede119c2368b2f07c60f7434f800b07ce0a3c5ae8dfb03f22bfa1f4c41d07d22bcc116822504622dac5948bcd11bb13e425087098bf63ed220ecb8509362f0420e8ebc83e7126c0f9443d802a376a1f4cbc1178e0fa409d844b089e237436c87050e1210f40208bb707ce24a45cd8f9f023110f61f487090806237436f871f02fa10dc21e8197176e2dac20d85e317520eac5e6470991ba1b643828d4b07d204ec0208bb70e1224a408c8197120a0eac5d4841b07be0f74006846d072d24a630a81b1122b0a3414583348e132edc07880f90e1124165e6861b0c2a11345b585fd0bc608bc50e48dd970a107478e48a381d201da1aac049095e0d52384cb3f0aba0f82326c64f0c99114e6f385b086971bc41a543e9976e2f1c2298ba908362e141f487091ede2cfc14388a28e1313b4384864f0dea1b7c1cb80030695228e5c28bc7176e114c5d4841b07d2125c276803b06961b6436e8d4b0e0a1d141cb8f6f01122cfc594856301f209cc16e8b6b0bc608bc2884777870e3e721f5c0510b810fa61f483eb15e5107620e837117350fa65e68bb707d2042c5c2803908a62ea45e388dd0376113430f844f083604445e083e7173637ec20e83450db21c147b78b3f0d3e158c15882c91b661ddc0bf8b6a8eef11242258977080225e2229cbb708a60ea4579445387d20e9c2298b6b179a08c430d861502162f1c2fe85e302fe2572229c45508a62ca222ac44b089e026c28183a488a70e9c5e68b85067a36e435086e305a61a5c6bb827706562d5413c8b3f01f210fe2b18272883f006c05a441d889a113c1b7837f06ce014456243eb875a2f321f4c905125a2f1c224893b089624dc227892911ba2a6c21f8bc1176e0fac1f483ff08aa114c20f841d124a0f441e9893d1146148405e8776920b2f1c48a890492331d242f3491592323edc5b5830b051624527dbc32b12313ed62a8851a920b1124482842d120d241622589049f631134225844f06ca0d9c23d801b07493e7e011801d01f2170459f847b1ede0e9420d8ba8925b2464195892c926b00ec498c6511ae524b65e388dd0c36185422481b1036e112c2fe892d03320eac5d48bb70ae6106c5e08933080224d2496c57f123223740dd844d0c3e113c5e08573176e2e141f38b9b1bf624b407c82b305a124b6227844d1bf62c4c08c8011007e0d9c562836f1e2124ae08a88de92332f1c224844b1256245448c857f11bf237c4968933086624da496c42f086224ea48cc92b022a24565e388dd0892112c48b8915085a246c2b9891908022f02495cb5511ba06ec226861f089e09e459f869f17820ac46fd8bb707ce2e6a46ec615089211340d8844b1f3e3ec4495892d178e10bc21688dd12620c8419a4e89817e3a227d9c51707b53ec65e3844d0896042c7d8894b085e279a7d8c449089a27a27d7c1c71f56116a38bc4150e2e1b6a7d6c6311c223eae70e853e9f3f11344c58f9f179a0cac1178b6a9f3f0eb4579832b045a2daa78fc36f01aa0f6a75fc405081627a2534c5a3089211342078a688b4f1134227850715e6124c7cf8aeb1e3e168c2d485a715ae0a2c01d83490db21b8c6a2865f1f562a7c75f8adf1bf62b347bc8045051e01a409d82d09d7f1b8c32f8ebe9f570a2c0dd861f007e055c1688fab0566013c6f183d300f93eae0d881b701f2158c08c8db303313afe75f8f489e3f3c7c5794fa9809e00fc0ab8fa781de01da78fcf9f09263c7c7d2c7410dc20d0a7d1c409148d3e060778de29d7f1b6c32586e30cbe1b6437284a71f02011c2668ebf00cd3e8656f8dfb15993e7e226844f06de0e041b98a9f15be3e7602883669e3f124c226844f1e3e2b7c6fd8acd0952133c1b7838106ce014454f45ed8c5617b271ec63703a9238e02d8e3c91c3379c2d648df91be238c4704f9b8c76170a7ccc49307b614d41a18f979d4e13327cac04903ed3e4e11f82049ec3021c7b04f91844a2f8a7c7c4b506d13e36241821e9f170b746e54f8987c2002c1ab4f878ba210927c2c23f1dcd3e0e10e847b0409028e04380a29eff021c7bf4f81894e0dec02383549eff13b41ca4f7d86f634927bdc29d040d3de62548ed88d37129c1bd84ce8c931a6c3244ec58b3e3b120f9c03b03e53dde01b803317a53dd66df8d729ee71a6c3474f719e5a07ca7b7c0f30aba0f8a160c29105813db632a86e28d1312a43444f6b86923da66df83e09ecf11141f04f6583e23cb679686949ec708c40f74f6188360e5a6bccd790a1d3d7e05284311aa93d762d484ce9eb7129c2664f599a960e527abc48304413d5601a83490cb2019a7a9c6e51ea31b641a44f4f806a1b8c36d865f0c9601a415d8dc69e9b197c034420f8e16083a7a5c1211dde1d863b081469e93011c0344f478906160a7a2c03b1d2f3a5c0f84f43810a028a7a0ce8109993cfe277868a9e7b))) (q (ReplayFast.packedGroup 6 0x169c3a3807d15d62f145d88b3900761574265868b1ea1132e27584ed16c62e8a03ec747098a0f845e3849304ae2d7c03e8ad515ce157407983e700763daa03ec747098a095c5af8bc7092610741a6807d071a0ea401d83490db21b6c382864b170a11ac78985a9169e2d3459683e316a501f626283e10996095c5af841d125a01f45344a6b87ce15740798f6894d3124c01d83490db21b8c382865f1e922aec554895987ce3c6a265c49304ae2d7c4ac8a691f4a124c23584cb0a6a112422780ed07b5256609d8257083a0d342628b6b07191d1e262825716be169c1f08bc7083a1a7c482829d12b229ac249846b15ae00ec2d4874694d7095c5af8bc7098a169c482841d0d3e0a744ac849308d60ea45d98b4f16ae2d3401d83e709da0d2436c86e51a960d5c0048a6b072d2ece12b84c5178e2d7c2d3841d0d3e0a7448289590b52124c235803b0e8d25662498bc516a200ec1a486e30d2e07c40f7827d044e2d9416e8b24925b187c26286150b862d7c4ac8aeb16be11ac224844f125a3e640748abe92b3113422589590b522d3c56b83e70752299c5a68a6b88362d4a4acc44d14d60f9c4ac8bb2978f2df412b8b5f083a0d3426283e115b62de41f38b81179a2f1c1c64bcd889a112c533841b07522dd25e3cb6b16fa1854226861f098a055c2e18b450b5227b25e0c5630b052c560cb8dde95f315745aa4acd894213e46bb4975894236cc2fd84830a3524de34584eb16c5107620e8b0e8e5f008c00a80b48e1310c44ba441d9606124c12b837708d62c2c1f3841d0e0e193c37386df06ae119e0008348883b2c2c12b83e71606124c20e8b0906ee11ac1a186d90dca352c1ab846700120e5c20d8b10883b13141d483e11599095e6ed833d126e13141f08bc104ae370c0198495089a113c39785a70dc61a5c0f88a9b15f237ec20e8b9d0e12089c0cb8b1f15ff03b46ef4af9898a0f845e08041162a089c1178af90e1203b40cb8080926f113422789368e1311342278afe84af2f34582870904ae11ec30a861f089613141f08bc1170a2d8c6ed8b97178e170c5c6841b0b5227d220ec27b04fa396c20e8bc69aef17ec28d4bcd870e2e6a1f5c1971d55095e12b8e5b179a2f1c1f5846b092a2dc401d87090b522c5a5d3c4950b8300ec7b2425787d62c1402781bb0c3e095c2e08a1d855e081a2e0c3eb0b8124ee01e80e700f5170658284c507c22e145e0446b898a128c25484a708d6370c1f58b0507c22f0449d8e5b0b822e145e3493b898a128c25484a708d6370c1f58ea704ee11845e68bc704fa2d742b189050e1224ec5d382dd06fa287458f82271d792f361f58ef088d7128c25484a71aee2c142358e5b1d4e13141f08bc104f62f326bbc4a9094e11ac72d85c1178e3a9c226844f1bf609ec6bb45c184f23a9a235cef50706017c7538277094e12a425181bb0c2a11340d8861f089e13142358bc702b6170c0a185a91246158c2e08dfb071917060dd861f160a0ac42e0801d04e111ae25384a908c2128c26283e10b4e2f0450e80330d3e0a74582846b0d2a07bc1178bcc88d711ac370872f12753bd625384a90e11396e226844f1cb53a9e25384a91d4e1c22778cb05009e3dea57fcb5d1bf62bfa753c93b08c23a5e01d837d1d2d396e59a8dfb15f5376e226844f161637ec5c84dc3889a113c5598dfb154135de1958b5c979b0104226844f1bf60d942e08aff0036065c1e980b4978f11342278b491bf62bf25e0c44d089e3e825ddcd450cad2ede14782d0975b154412a4ba9811e08725d3c6150c3e170c6d94b9b889a113c7ce491392263e8c48b49138802103c48945a787c20eb42d34b8582ae2dae0738de296c7112c227809107492d7e1bb837316f92b8e568845515c51de60e6877896ab124479f4b3f84e20be2595cbad08362eea2d3c5a715b52c8e7538dc6962f0df43a3cb171e250f861f083e916461d1c5954a1d889a113c25484a714392cae24a845516522cac01b81ef0d2a1b841a48b889677008c08c4b2b86de3ec45ce837717891d1e59583e108aa2c8c594803707d212543a3817d16751d1e59583e108aa2c8c594803707d212543a38b3b9e4e198434a8f628e8f0f845918b2b07d213bc22a8b29006e1254224844f0e8e143c288853516762e040f786950cc21b847a18f1f06911d1e01b84950e8e1a5c7b14b3b8892112c2188ef5143d2cae1f08b2308aa0fa45958037092a2c747968b2f806e12547b14b29846208945954b23874e0f82590c0f902312c5e753834895e70e041a34ac5895201140fb4a9b892a07ba53ac03f1f4d28765ce8dfb162925de1c08f4e92bb25c42178a7492b31124226844b14e229d45358ef1085e042c4b8446788da119c7c4493d817a073472d80da9277113422784a9094e24de5818dfb16e1193619d83e301e61932496c047094e0dcc2498449089e3e64494c0d51ea91c26226844f161e37ec5ca407d807e055c027807c8d4b03e4139465189f2146a1f1c41b1edd0f861f483e30e1202143288bbd17662e9c5c0833d09e2124c01c8d730db21b8c38587051252241459d80f30aba0f84007868b07ce010c25185c1172d19461f483e30e121a943288b748d4b13c43288b7908363d8437c86f70d4a193c7b78b33120a24a616982251b85194624980391ae6089432849058ac603e414382728e13) (q (ReplayFast.packedGroup 6 0x100c4f55055845a30ba64dcc45044a326a81ec23120794056656822518cd404e80a9012a0a708b41118c18a0a3313c1128c9e979f088c5e7504f83ba0c7c6e8504d8f3e1fdc20187fca09707cc72f8f1ca093125424c849b1a3d411e25d8204a08b12ec12382049d0712a474143958de20e52821c49d09c53da67b4898ea013276c4eb840113a53afe75f9008a083276c4eb840f11dd40fe81f840b081a23ea81fc8f7082227ea81ec227179d32c61128cb09f233e445ec41f1808a07c2724c2271c9135ee022849903e300cc6bd81f0a077049c0ad406b868e00d403550398446341a81bc03515e6397c6bf5035844e323a819c6311f5540c61188cf4a05f0aec3b046cd8d9a1aac744502d8462314a815cc55044a328a814cd0d09923eaa813c4c90a7d409624d8ebc9c3b387429d4239841608e27fac6311c4902be485840d142502a605480af1a793e5e6f78ff51ba53d8e497840f1f2d39c619f838c8da33b4c3688e708d6f1adc13f48e18c5e2382265c62f08023d8c2655023836606e404e8126a0433a9c0d082d89d2b104474a4fc1857a10242c381211f81407e02481f888b30af420784588d7f1aac35f501d83b6117a802c267200a0bd21acc04906b1406e01e80789f27070c7c946998d3201a280ccc5f06f631927ebcce319de0dcc66d4fbf8c42187415981bf1fae3efa2c5c4330b153f5e31080fb1fad405e2b18270946f28ec51c842d146d405680a837d07062fda80accfb06fe2ff2809cd0519f20e045fd50119d8a247249cc4b906c9077e0ef845e923b247449c4d278242047c5294d239a4612e41c64d1b9a4e0dd468d500f811a022c0df426d81fa0b7c136500d89fa0872805c2591d7140264fd83ff13d9401e04b81bea00b06cc157500387022f52302c62f0c094006784888a9fff3d7c2d74fbb89fa086a16ac1c702be343436882d4902f047c7dd4815902e20542464fa189723e827fdc34f1ff611727fec4b109c53fee7668e549ff3007c1b4453388fa120c2994761823e16243b04ff7855e0ab409982049e870bcc7a182f49feb05d410e44598c5610cc22c4ead8c4e3ab27f9c5871e293ab60e38eac9fe310b47604fef808204627f6c4f30a353bce0f181e705593ab61868eac88b3070c22c87290e4e19cc33d8ef3028d3ab621986058c0a1162704c4b109c136e66dc830702be3ab20a2ce0902893c2e3928d0c9b93047c0e582b71e15288e1fd83f7026a0da23d2c33f07ed1e8e3d187a50919208e41088230919286e09582c91b9d17fe2ff8a2307fe286a2ffc40b080a28622d9c4c9132116be2d985ff0b5d181639487270eba1d242d686051b911a06049821c88af072c08f8456876b02fc09283b4830b171c0b085e90d02061274fcf150cf11a1636486848bd7172416b458b9d3e17aa1dac34f0b160ed2705c62f08b9115e70584569fd704dc1594fe98386189c219840f0bdb3a7c2f64fe78c5e37062198ed3061a37026f9cdf308b53f960e581c911713f8e31789fe9fc3100c4f646fd86320c7c13943b58dfa0ed2730c11f1cc13f7e0d982b29fbb161c1f94d0d8c621172605cd0d18153f6e01d8d729fb303d409c4fd781fa06fa7eac40714350d6625783589fa704dc1584fd18eba16aa323c6470d193f3e00e80789f9b103477e4f95895e3e527d8cfb11f4538de39686d508ba067471b4fcb81fa3efa757c1611d5e3b42779c1a1030935ae2198ed31ad63bca0c4c4331da636640c44fa59f4a371a7e4c057040d3f1e167807e831f02340c74fc5862e3b72229c62f08a5196602d820480d719640354d5b8b12356c74a4fc39a921332470c8e108b9302e6088c0b18053f0631381c90ec31d842d64fbf85be09ca7dec1cb1f79398e08f8e629f7b103c08f862f1e153eee33981469f7318bc0e5840f08b9107e008841e9f6f241c20089029f6b0af44c04fb1881e102450c4fa39216288c2018a1a831f063c05a4f7180823dc27d0c3b900b60da27cfc2e3043d3e6615d89829f2f102c47f4f93828e06840c04f8981f209c27bdc98313260aec4724f7781ea04627b8c1970232008c05a44538816114c22e4f6d931e2394201898a87130e240288f8e9ed70e2c03f4f69881a23927b2c659068d3d8e6f3845c9ebf1d743a74f519f2e0d227a7caf31eda2b127a5c01b04393d0e04b821c962f124c58b4f3f88123d2a0a5c1cb02951dfe0e5877e83f7079c0fd4e5d8392397274bc4931d2d36062168d809e0f10347834ef38c523bca74ac1c91d29388e1828e229e77125c1a147b7838e1eda3a3c42f0e8d3cb60738edc9e4f00dc7b14d77894235da78fc0391ae53c4e1948f3a9ca30c3c7284a9b80662a6a782c03b1eed36e61838f0496270cdc6dc47398c721ce220ec41d16252bce2498af296c7126c5b14ef5807607c2778c4b10966188a160c27905813bbe25b8f929d4f162414b4e5b82de10a2700c05906cd376e02a81be9b8712a40fb4bcd9baa081c0948e00978f3a2c1394bb383c60cfc26085cc8f6f10bc22c47b58f6a1edc24644cb8802132a13fc25904fd2e1628686290a792dae05e8521076919160f0864508bd2d8e01d8f7096a7023c10f4ad583a60cd23a3c1610e8d29a60e38184925b07347804747838e061a265c62f1ddd095e224844b14de25ac2198a7280fb095c19c846b098a2d7c5e3849307c2) (ReplayFast.packedGroup 6 0x202c1668dae979f2f3c5e850e786823e1a872c5211fe9438e4428855060e06123e9c7d3086210cc44247d38fae10b43e950e1825a0fe286fc5930f494376395866b1d3140a608a85829c9f102c81446378c6e4072300c53121b90d3e1a78e4f07fe180286ec33f068203441de50db835e093286cc223045e32ba86bc341075d43561058df0a08b05bc75d4d0f86f6343a6f8ce991cae3a2269ac0d11a6904ce1638595055e0ab40dd8133208a188a3dbc15f038e18bc2008df10f6d245e4d688e9081a2692487c90f0822102c48b490f9472103c48750d385623cc625e859f1e6143461628de8a19f071c2178df2a19b12f42c98f3089eb13cc27a862288b30c3422c50cba0ba23e27a3c4731e8d432630e86130b8515c62b485710919431e31f8ebca0bb27fc15e89ae9fc33f8482e50c5832e3fba861c33f06ba3f4c24650c1881e23e285fc49309523d4285ecf4518b142ee09690b98b260fea85bc1c7085e116a85ac4b72169382e0e68e0aa16b04ac7e450b3930e22ac03288e49fd7167c7f54b2387022c8c5794ef98bb60be275cc30104b23b2c77c8eb8a16318dc22f4f5d89523d72857c1431e9142b604d8503043942ae2aa84e6a13f006c0098d6ca1030edc1b450278b2a4202511c63f1445408631c83210bf93a3e2268e8e9d630914102419d87ea0db206ec49b1e3d035e06b819d01b91c7605e8eb116d5108622d871d0841401e2e98daa9fb341b43bd4f4b8406080423d8f4a9f570c2c7194e1d9c3a3842359c3010d65362e31f909e875705bc7208d8b07560662777c2190126401a75ec2c70b2a170a742c40d08b93a062918e598c623eac83e4d798c623a1483e4ca7838a3962131c0f304c507b624a81ec985f3f640df4c25844630ba5e4c49b092a337a5dec47b08e613825cbc47f08ee13825c0c48108f213825b4c1e5204d2c9e76286591dd12c462ca82ae95df3094653822518b9192632481f695830edc1c44931893235e479343b58a4a0ed23bbc4ef0a211b2e5c086cb0eee2b02365c49b00761b2c49883e903de1a54370834906de0dcc5cd8b96926324c4224844f01d20e2c810493197022bbc01b86cb093624c23bbc6cb09363a0475e46cb8d962bbc59383e08d971b2c3bb8ac1177a2e0424d803b075a2f24117834716d21b8c32f8b1101da3d14034827702763dc2588c043008a41847778b108eef113c8558b97089a1dda855d0ab20c20fa42358bbd1702126c78e86d90db635143258f95099a08d429a80ef04a942ae1c58449089e2c9c57780e9204315541ed4b27893e08c4112822d17922c9c5b485fb0a9619425decb8106de3a045608b9b172e0dc45de4e8186de1134227838106ea0fa40bb8b968d972c9c113822515de0eb45e446b9893a153428d45ed8c5617b234dc49515363a0434d46478c8e07ba359c2b904b2172435c86b304fd1ae635c86c720411ade35b86caa15310cc0e38ec0a14f164c1fb50a58aee15ac24650a38a5e188a0bbc4b506c905ce0bb8172a1431b941a8509f858e2b52511c2cf03b20cd23b2c5930ec905ce0b9802c8b2f17542cb839f0919165e2cb8a22873f0e7c2124d5b8576356a2eac5d50bb2123284ec6971e4d426e25985970919000e2238443000515162a286228113111c221808909e20e6284ccdbf0685000e37486e50dea1b641c9800306913b6622384431db1406e11a825481cb02348078d6101ca406a84bc447088613b41c84f33888e11147994ed9810e0e4a74dc04706a5098e2ae826280db01b46e7439789da0e5a4bbc4a9008a1b644bb8d451db10fce6868e9b07e542562ca86229ab710446ad509180b6424226cc4d909aa123262fcc5918be0dcc6325093915a0194474509189820da276bc2e51dad139623d847309c9423e745826ea11b12dc103508b8ac2157c3114187838a0c3c05081869cd307147345089820a044c0664e15817e38525a8cb51037d421e30485b0a10b16442c7848ca10718fc166907ea1030b24723425b84b60a5a7eec12108123f7283fc31d15a905260e48148a0fb18c477e507b870e41aa2d5c62d1dfa1ca4395875d0ea216ac304853ea0f3164c1fe507786ca24e483ac4bd0c4541ce26489aea04f078c1264fff833205ac1d24f5f89923ffc7944e759cea0aca389c4c90a463d7c3894f298c5a409a11ec44706521494794823ca0e3238c126506f8dc23c727fcc4811ff141b6238847b0a353d7e7af853ea0d7014403d4eaf838a0c3c0508eaea0d313d428d5067863a0b2c56a50298c5a40a2832c4d909aa1732831ce890e1e1b54356506180fa0fa22dcc49d08f613d42dc84e09f5f18c47d7503393fa10c44a750098b2e0fea72ac5251ca935fe0198d7e9e4f12647934e418ba239027e9c5971b753ba62cf8fd28cb3130432c4e918bb23ba218dc31b1d21097e19e825e9e1f10047874eb79d763ada69bce711a6d348e7388d229873310c61c8373186d3ede8198d0c9f633afc8044fa39f463ec47db414583960512815cc232055309611882271849308e1178c22996332c46354c238462089c611505f9e8a33e282ec9fb13d2102447b505b98a608946505047809e411a7a2c49b1e894106111822d1849405681f90409c93392480a5059931e23942078992897712ec1014e1f8c62387c29e4fe19fc223ec20088f29fc3103c7f0505791f2)))) (q (q (ReplayFast.packedGroup 6 0x381c74c47818f0a18c43f185e70c8a09441ed81cd09021fcc05e85210fbe1edc3c085071b1239a43aa87c50cda1b54402873116d6017c1a68d8d07191e063ef8521017a1e0431881cd0882079c01281e5002e1ee404f80b5075203646ce848920423904332866b0cda142c28487eb0b8a1fe436386fb0eaa0c9430681671b0a2dac29f84ab07da194c2ad85a5052a39b23dcc0bd039a079423f88050f8a028406c86650df638e23dbc7df0a4202f423c8487101a146c2868b851b3a1edc3aa479387da1e4a3dbc09f0daa38e23dac09f1d311ece0508d9c8f5f079c0f181e5036606d473a47ad83ce079417882f3036a18645b445e781a214c45b445dd8c5214342f3417982f217723d5c52b04991ea62c98ec304a60b3c6cb87a7807e41aa302c40f0c091806161907e85eb185c30883150c020bd23d2c2f505e21e8e2808ba88f4329dc4b6843114dd1dc67988e468e8f12a424a84ce8e6b164426145dd83ce07942ee82f888bf117c5fb837b19f5117e1ba837317f90a5e6788227192901d60e68e7c804f18c47864021877a0f6a00cc02706de008400c8d6d08bd009e03a80270042006414b807b18a10a5e1e88c4a80eb0a5c3f880750f410a5e22f80ef02760a5a389d03d1f211b16362868e8d83165415846bb862e2b5235ac0351ce119fe31684c91ab519e66028c0d06e630522f4c2ff085e1eda03ac02700ea3142278c62d0e25122618b9028890b07346bc447f865640aa23bc5512055117e0138c508683082c368433f8a4a3fea14bc0271bba314213fcf451a3106261838df48057183c19a40278056006419f80270f4a0fe48758611035a062448a81188313009c86f8115189a009c19f8ec5091200ac138831b0312076e15a88048313062419f802707f206b43d2861108be43ac30e834103720ef43a38617084a046c2c290df1d8a076c3df8849110e26c442c81cb02ce096414b882d0d81076e0c4833f004e0fe40d687a50c22117c875861d068206e41de8747088e185c212811b0b0a3b14207862f0f561ee43d487ad064e172c12c8ea70d7a1cd429290ec83130cfc01383f9035a1e94308845f023643ac86f8ec5091200ac23b848508fe00643de8893108e0aec34f8189112e15fc08c88390636215412c8ea70d761ad413f82fd1045062601390eb067e0fe40d687a50c22117c3de90df11263b1434f83410c2e10940d9848908ee17843138c4d0fa6160c3eb828d03860bd487140278312009c0ed880083131e8c200880b09e21f1c013901f0f460ffc0c485730bd2219c0c485e9085e0584534867b0e4e15cc0e38da307a2226a2f4c42f038e18ac0c2418989e2009c2f481890c56288c2b99001064506262f48573031117a608880268313009c0c485e90866203a0c4c1c70682222c41a81891b82027c73245e98682150475d8425120a05742e28df914d219e433f86c70ee217a441f885d1d92212a3d1c4f1004e0d043e781111066076c43d81c70f4615cc44084330c560c340c288770a82213c4828db91bf2096442147a389e21f3c01381db10f6071c0888833091211dc43f85830c5e439c43b8161085e37cc184881c83b70444244847703b63bfc858858289e3042c013c4f1004e191443d4027804e1fec43787a30812101c1e788648f471efc20283cf0f5d009e013886f1c7a3132013d045091211dc242847f0c7a1ef44428115080e15cc41c802710c6225c415863f03a6171c78982fb062e065c41188550416059c16d86c70ed21e8c314888f09ba3af442382b71d711e8e44288970b8e0d0473285e689e3114487788610f6a100c3d987fb0ae641143e184f1085a18ac2e3848908ee121423f81d3004e3c4c3d382fb062e17a43d18ee50f591ed68778861091211dc242847f0f6a103c43f87fb0ae641144408877085a18ac2e380271052074c78982fb062e17a440e884f1dcb1da41058ee49e2718fc19f8f12a1df122423b848508fe0ffc20687b490c3218420187ae90df1ef420488928f67100420187be8e8f21bc3a387b2a03f0bec5114f13866a16fc80f838c905b3c4c013882ca1db009c3d344f18f72100c442420f810e00dc24d822509e235cc10786d8a1d70cfc87050e9836e188a1f1c03b09360f8a7bac231187d0f8e7ba83e29deb126c77a42ad8b2a0ab286bcd4510d540a60b682f0a03f03bc6ee4f65a1ba41f267fccff06e634120f9c27d03e524d624d893498a3314423b847f067e3d946a38c0a9ecb31443f84edf892e0d1a738cf6500d1314619f838d0aaa0f4c625c02704a921d620d8f2e90d712bc80f47e7839a03623eec1cd1dbe116a3e9c7d30fce1f72013c24f004d1d1e207840310ea437c435467d8cfa1d1a5cbc6310f0f0584867460183560cd2013c787004e312c2b9810b04a218045cb864507b5312e1288c4b0c020ccc0ea8c4d059e377423f833f1b1a1f82626c48908ee40a2625c60104a2312c0858daf15aa18fc1ed8b97972e37747384c4b88ee1214128851b0682065c1d7480583a60c846e847e1871a0f6a013c027003202d43f047e78fce225a3fdc02b003215ec08c47e184a21f823fac0a11dc11f863f090d708ee121428d47e7885e222a3f0d0d70a0e180428b90e70bf61f1c3fa83410ff61f9c3f0830901423144626841b18951fd60e287f50fc2201405e852101421dd46ce862d1002) (q (ReplayFast.packedGroup 6 0x79c0f18feb10821acc73188730f861ec2007c5e7001e1ab41498e88801f179c29285c90c56073422080bb06521cb433686d5125a3bf474c87310e1e3954018804706f2003c0b183ed0eb61abc3cc41639afa0d5c255823c801f0cec043802905f6179c37786e90cc6003c37a80a502c63cbc3668e6a833700a417d85e70652079c0f187910f2e1e243c7878b088e149431585c904163a2435686a90d561cb436a86c90c1a39542f58e6b04b2066c3c6845d1fd61e4a3ccc70f1caa3a2470a83791e5e1be4379865f0dce3d242018d7c816319143cc882f0fb2179c4388525088e22340148329016222643158317104a215c2e4820b1d121ab4355872d0daa183477e8e550b0a0fb41a683f710f920be3cc8645111a21c441788990052179c18c882510ae028486a482f9dc20284412482d86e23182415c1bb037a0172414c49d0a35208e02c8dda903b136c26b848c903710c4757481783ea375425b90608d6f1adc76543ab83a618e419083aa902b10b44ea442182c2071c2104811890212dc25a805d0059134e76290911dd11346269846109a112e625c90748ae3353c7ca4019803215c2407c0192149165e00c85968bab00642ea480b8032426a0b9c01902e5200600c9088815b00640564169803205a23fdc01920c91fe600c908489b3006426c47f7803240ea054c01901511fc600c90228fdb006474640c38032030a084c0190211098600c82608fd3006454447e3803237120fdc01903f51f6e00c8ea48faf00646f5475f80321d7a3e9c0191b3d173600c85cc8fa300646a847cf803234f2093c019024d1f3600c8d3e805b0064016448d803212323e4c91313611f1e00c8d5d0a02429223cc4790902351a3d9c227046230623d7cc6d044a307a3c2c5a31ec5122e0e3848a826718fc099425b83963a12091c12304b50ed61ff83b4897b00ec6b2419d897a0672036c12900d919c60478ed6819b006411a85e70199162e0e38df2891718ac2c541858862061219fc3ff067d121e3158dc084a70c3c6b541f1857a3ef2058c3210053094c05880290bce079c0f281f10fbe082c6448259022a1f920f8c2530bce07c4149c20b0fbd07c63f487b503ce078c7f580b103ca1ebc3cf87f70812327a058c78503e2079c0f282931bde204c01486710dfe05bc40f85cb07ae20843188441016234cc2f385230652122c23c8025090e12041e283d310323fe41d28815017e0ebc283853d09d21d542c286d51c4e0ff440d41f18f660bf42f3820b0ce2035401481e303ca02c482983c507a63fe4820822d0936309c0778bcf06ea07c23d9c5e70f0a148c338802903ce07941498def01620f5c6118853078a18c4426853d0e96366c1118e888f0b200c1ec86718f0a0a4c0148805056a1a9c31a81d30756094c2f3832901761f7c3fc820b05fa110c0b387e520ce18042bd879f0fd2201c0e4811f0352194c35686711d123a543f983c90fd91ebe01488071b161fa203ac63100e91eb62078fb90576205c39440298f8a00a41eb87af03ce07941498def004a005c3c4878f016a1eb23d7c025002e035412980b50f5a1f7a014c0290fbd1a9e80d85e6805300a42f3820b04a500a63ef802904a7079c0f282931bde1faa014c7c50d4e0a4c12981dd1ba200a43d787fc805300a400b87e90f6a0b0c08c47af838e079418181e71912179c12c88030fca148c2bd88071c9e1eca353c1e50526179c0128017016a308c3d687d50f061a9c3ec87af0a2e079482a47af8526079428b902a8d4f148c31886a71b511eb614985e7046a0794181902b0a2e0952244c7ad086612223d6c7d1085a1f52244c431110511de2188ed485271f7c3e98479090e11dc129851b0526203428687ad0f5d0a4e3e387d308f2121c23b82530a3620340f381e505e6171424481790bce148c314850d0f5a179c19481e703c62db46408cbf05261fe43e2873308621da476847c78f8e1f243f447c78f8e1f7a3dbc1e703c61eda3e3c80d08f2121c23b82530a361f4c28687af0f8e1f3c18281150f991ebe2f381e50f5e328a3e9c4770f97094c40147c983ce078c0f282f305e2185c7ef47c1835a0cd23dcc1d31d2511de2f3823508ee09523dbc2c705591ed60f381e321a11ece7a28c9c8f5f082c3f544778fbe1e142f387af0ffa079c01281e5002e11dc04f80b509121fac1058df107861fca23bc80d03ca1eb423b47af8bce08d41ea82548f5b079c0f287df061e0c143f584890f891e762f382351ad1179e32285e70ff91e060ec8dd08bcf1f8c127879d0fbe1f8c2f382510f021fcc3c288030f6e14840e6907d0c62389439585070cd61ed43dc479d8fc609442f3802503ca005c17d87ad0f5e1e7405a87df18461fcc3c288030f661f123d7c80d0fbe0c143f5479d8f921eba3c0c7e30f020bec3d687af0f9615ec088879d0f9e15fc3e047cf860e0c3c409479d8f3a103c3ed47cb8f0204543d747c18f82103c44e47c9851620123d7c7e305f61eb43e387c9021618e456a81d30fc61f4c1d681990f5e1f3a3e4c7cb0f92204c18487cc8f930bf417f87c88f97204441783030f951f4e31c81e703c6079456a90211cee186412681b905661f3e2b982d08f8f1f1c408882f060a20ea3e3c7c706020c2c40947c7904e0bf442d47c3825a41e23c0c7e304a21e0440147bf82160c8a3dec6310a42) (ReplayFast.packedGroup 6 0xd0c1a28465000d186e3778655052221aa292c07d06de00bc0de81bb036206dc5a885250c422cb43238afd0c362d3a323c02f0c422cb40dd861f055e149403e8b45036e06f40d88b5106de384c5558035068a1b643828959169d1886292802f00fa2d140db81bd037606c45a8836f169e24141f382d31e3a1b64372870507162aac023835708d20f7420d8b4d08aa0ea41d38b1915ae1a845ab4525805e01f41c28b4884af12d41b6417781de3daa03ec02f00fa095c5a481b7037a06ec0d88b5102ee2bf430f82b10a4a1a7c5a78b2d0c370f9c2f58f3d1e351496017807d04ae2d240db81bd037606c45a883711689095e017861f037605dc15886470c42095c855857b0c35095e03e81770c8e149412b85732155095e224844b04ae042c48f8921085a2492310c647005e187c0dd8177056201f4224844b0cc615ec310869f166a09e42b98a368cc711242268fb08c4300bc30f81bb056215ec3104525805e187c0dd82b10892113409d891d0ae615ec34f8525089211342258a37056e29542018a528c8f05dc017861f03760ac4323461b8d3e186a326c02f037a06ec0d881b716a2191e34f85c08c431a7c292c02f0c3e06ec158861b16e2149459a461b889a0dc45818b3316f20a4413c83e7145517065be8b390a4b126c13c85c082ef12dc24f8d46805f00bc0fa852520c2127c2df81768b4f00fc08c4525805e07d4830849f0b7e37b220ec4b709c505de1e88de480fb11342278176805f01f41f4802f07e316fc855407d805e01f45af83f107020df42928abe87e32d7c226844f16fa2dc41c18f9d155d01f6262849508d600bc30d8615089206dc22785a700fa0d0c36d864b099a14d419585fd04ae1bfc1ed407d805e01f42d18449089a3ec45be407d898a0f8403e844908961d1c25187410dc23c7456d819704ae15cc4ae8a70805f0cac1f885a3005e10741b784a28a8b124c7d244a387d212543a387410e7e1b843a28f1d16b6128c2d38b88894708bc2f18d550eee15121f8c32b051600bc2d383d10c3618542fe8449089a112c1f884a313ce26344f989f113ea10042868bc4894711242268431085a26b44a7898f02160c2c7f08b6487e31134224844b13fa27bc4fb89951406100419483a907e105e6216894c805f00bc1d6838b094605e41b78f1d0db21c14372802f051616fc1d48621008e191c5858b0f16120f9c20d835708d20f72323cf1d0db23514788886b02762eda310cabf15422aec2f5c3e71af905e6145836f0c3618545818b7916fa012425783e706ae1bac3278f1b166605e407c85630dfa17f2251c02f07a60a2c2df836f06ca2e745b88b95160a128c55981570bd5128e78e86e30cbe00ec0228069204a04ec1178f7116b900be2df849f06de0e141c5802f07a20ebc22a86211652128c8128b708c432bdc56d8ad10c1b089c81244a39652128c30683e7204a2de2306d02516f9128e2518b89160635f42bcd09d0ddd128e78e86d90dca13846be84a31e422a82017c3d3001e16fc310861b037a15346c68bbd08fa128c25a8d7704aa08d41268455071620ac017810f02060984162875f01060b6c782857916e22e445c683e3166915e61b785790db20d145818b7516662de4024864c8af31b946a287050af20f9c78d8d7d15f515e67ca8b0a805f06dc0d88199051606ec30f82d105662c8401785790bd62df45878aeb16ca126c024822d0c8d17ae224844d1fc115e6224844d172a2d7456f822d1f45095e224844b0f42095c217842d12e515b612682548a9f055c03f454596ea115458e4365889a113c25a838506c914f626489528a4b2e6c5ca44ab9dea126c72f8fda891314843188e2d1b2214f2240c0bd0a42394a23bcb3707ce2cd21f8c3f108ee1154594447784622caa1f8caf715ce089c20d8ae2817f0c9405f86851cd50ca65d1841b17610bd600d807a85b72df459c8bb107c62e8a149c1211e19097e0e582bd099508f616182f5200a0abc30787c0847718fc3e08b10846f153c2a241a1807a3a820cdc5790ada1232065c0cb019e09820c3c0f9218905e624f85bf1781058e11d86071cd502c60508e728063058423b400f8d4e0f0c007401f8c6214fa007c79d0162007c00786450052179c018882110a61f5405081790632071473c8883112a199c0b0848901b319ec0c34031801e02c400f87c5039a179c01880d9014239e4332866b0df61cac7698163109a216c428870f02cb17441c7842482c700a40bc8319111103664098179103d00c601482fb02c2036440983190062209a06cc1cd00520bec2f380a10cfa39e2058c01f001e191401482fb0f061e5c3c781790f2a058418c879b006318ac867401f803e003c01482fb0bce1e0c3c8878902be082c8318e89071e1aa43648e6b0b8a172c2128794803f003c32285e7003e21b441087d5041607140508e891cae39e200fc00f0fe61f7c2f3820b1be202843e2400f80520c844068029063a0c5c05886450bce0bec0f381e30336003c436882110a620dc1058e890d521b242f58259108a3fac3da87b710f21eec7e08890801f00a418e831702fa1fac31581cd0bce02ec01482fb003e12042e4800f103220c410583d106d2217c0b1886907fe117439487250e561c446cd86c70cd608ec11b82db0bd6036406d86090342059c0b28031008a097c1f841638c56))) (q (ReplayFast.packedGroup 6 0x213604b8f9e8f2323dc3c888f2909722f403289da8a0b141424648498a9e138a2edc5db0bae2072423c9c90b9227f22d8c62d0b61189e3178627152921162868d80904b0d0c1f38824820f041c01647d98fb21952421c4f50a3502b605380ac85cb140417248418952129c63b483f9056185241dc4a11e8e146a41cc63f0d5120de28c851505c520d63108eda906722bc15b889e85cb0b9410d460583961812418c00706d520be3658200905b0b8c1a1482b8c2e0b84157482786d6302a103c817040d20962eb848c90473a3c2cd848c903f162440cc2b911c1204e4098c5706ee316a409c37d105920365dd80688fe740645ea47eb89720da2171c59d0b321232109c2350bce084c1718127037d14be11a85e70a5e14ac40744ff89fe0d0a0a2c14504b51fa62db85bd06851f6e27c848c8fb30b8c0df43f580b20fd23eacccd06fa333a3e2c7c519f60ddc67b47c586e20df4680445f88be1f1467b47d398ca400c62c47a5811e1e9410c40b5811a02d23e8c9a5061627723e3c08f0a06372c78483a48f8b34041c08bf88f7717d431047b789263d420acc15902a2188a3dac0f900591ec607580df037d1e7624a849918d51e5e21f826f025e1e5a3cdc90f13611e662ea84248f2f1b0415884b309bd1e564c78983130e26244c583b512fd1e4e0f989b0812b026404a860c8f230ffc20188ee8f1f128c138442388461e223c6c78d18c60894654478d844e08c4613478b8a8e3ff23c4c4ff07491e0e2ea842a8efb0bbc11047598ba205ea0f9c75903e51d7e117875b845a319a3acc40b080a291a2ffc5ff1426283c2008a108e7f10cc216896a8e4705d40b8802c87eb0fd474e4239825606fa086c52304710406080810d019908f6133831504791c3e24d8fda8e1b033412646cd847e42b2365c05700a606fa037c04d00de1b26025844c8d5f062c0df46ad812e06fa0b4c1bf02d219f2355c4a10bf6153435c90691fda0fa45de46a98b26170a003c00710451a9e0038ea08343001c0d044b9800e12e211bc007046d1a8600387c68d0b001c847467d800e3dda27ac00709e9198e0038c2e8cab001c777464d800e428a072c00701c9191e0038bc68c47001c8074621800e422a30fc00720ed186e0038e208b73001c2dc4615800e4252306c0071ac117060038bcc8a9f001c7784525800e36d2251c0071d1511f60038eea88ef001c3f4446b800e1f6a22ac0071d45113e003877c8497001c125444d800e1d62225c0070e45112600387d287d3001c6ae43e7800e360a1f1c0071ac50f860038d5886cb001c3e84345800e355a07ac00701e903de00380f68687001c31141bf800e06fa194c00703163dda16dc00709fa1f1a132c00703c617bc2fa85151baa1232131c49306910846077854e841f0c5410d41fb88fa11d427141f39472100451a41bd8aba09920ddc9b1080226b20dbc5211f5d06c61189024810700cc0228068805f004475940078d9606ec224844d0c3e00bc00381b1010641840fa82b1037a06dc15b82bd14b22974201864c837b001c1f4802f037a2e9c5a241bd805e187c0dd800720c207d41588083036204ec1f48449089a19342d4891d13620dbc14684a2836306c40dbc02f0c3e06ec003906103ea0ac41f4849508d60f8434f8ad7168a2d3c59683371fb60f8c2ae86d9126e2d320d8c02f0c3e06ec003906103ea0ac41f4846b01061a7c2e085a9036226c413c8b3300762c5a0d8c449089615fc088892a830f0a140c34083800e00bc30a861f0b8501f63588262800f0d94003852500fa0dbc01781bb0c3e2e545b88083008606c434f82b100763c7402786e31566197c79b41b1800e01f45b8852506de07ca041c0070a4a06dc04182791669020e0db8277000e01f45b881bd0a4a0dbc24f802f037606c430f81e70d3e24142b182b105a63c7413e84b70db21b8c5ae848d0e161a5c16e84eb163e020c0ad81871ace2b7a041c4b7007e08140168235010608420dbc00700fa06dc5b841bd800e149403e836f003a03e40de8b7103e711dc59a41bd889a113c12b41b786de3d12003c52500fa0dbc24f802f0376187c225844f000e06dc5878b7d03c612dc78e86d90dc6352c34b81bd03e612341d28563003628720f9c455164a13dc3068bc4837b2df416d8ba3065224142b18f2f091a2c9427c82dd178a2d9411781f2836f01f4292836f036e2de401d8f1d0dc6197c1c590af157506de24f807d0a4a001c017834303c612dc0dd861f068a0abc2b1848d120a0b4c143844d03620f9c1c5815b07a20f4c0db845507520e9c0de814311e506f65578ac9154a1a8454f41b785a6112422581b7022601041d784f90a2a237c0a18aaf156e2a941078a9e836f06ec017861f055e03e408c81b703f609520dbc1bd036e085c055809c868b01f4292800706860dbc34f8e13068a2de459b847784f23d121a2c34516662abc4ac8143008e00cc7a6870c868b00ec78e86d90dc61c1432f8959215e2aa21a1c36f005e06ec30f82b116162c0c34f8f1d14d62bea003c34d06de00bc0dd861f03ea0ac434f80071afa0d0c2f5847716f20a44435906f0d390d0e017861f037607d4158869f06de2df459c8291068a0d0c86b86d8868b126c5be40078dca1b640038f1d16f9001e37286d90dd6193c017861f037607d4158869f069a186c23b8b33166e) (q (ReplayFast.packedGroup 6 0x23a4456873d0aa215cc54f473d80ca26bc3188e5d045a08c41128bfb18262b345f044d987fe07f426c90c91b7a29c439e88f7113e29cc47c863b1f3618542c988eb11e62a2444f4a73a0fa1c9c39587490ea22b244ccc30b15662e1239ec5730c7e431c2e188330b2629ca26cc3ff03fa1364859899889b30ffc00781fd0e7a23dc44f81cd0b6a16ec24f84c50ad615cc47e862b08ba1cac3358751152a23e426a84d90fae1a8427a8e4904a2027c73c88e6952b143429d473d93321cf403288b8933316ec24f878b04fa09e41f4862117f62f9417086a48e7b127c007856b0e7a1f5c7fe473d8aaa0fa42e285730ad60adc2da85bb093e210c39e82fb1332280445f86311529266624f84e3096e16ec26290a9157e26fc4a882ad0d761e5a39ecad5066a1d6c0d780f687ff0f640fe83ff130226b447489af0396343439587510e7a265e2b989b28e7b0f644d7873d049e265a1ffc1fd07fe43246de8a71133223dc5648ae387b223e412988db14aa0c5c12788ed1c46239a4ccc2b7156e15cc15b83d90396431c1278a69137e2aa44cc4adf8e4e3fd43a48ab38c0e17721ffc3d9093e16ec2da8ffd06860ffc5594ad791f22afc564c57311f92afe185850d0bba369c29d4ab3893e0f6427184b703f629ac52382ad05c21e5a1ffc5b50b760f6424f8ffd0686283c523824f05ca03b472441fd922e2acc00783ff10b223bc31f8593056e170c4da849f03f90ffe48b8ac9219236f455f8a7111ee227c1ff88f30ae6164c47e8f9b061623e47288e3311b610b472d88f49593003c48b8ac911ee0ffc47985b5093e15542718ad1896a0fda564c5b50b76127c203840d056e27a44de81fd8ad604c45938d711dd207f43f1843f104a138a559c91707b22b445598ad715912b6e1cf88f495af128423985730a352b4648b885911de0adc1278b2713692ace7b4891715662b2655f88f707fe20e44794abf881a2aee15b8ab7a18e26f2559c3d9093e16ec2da8ffd09c612d45238343049e0b94559837901da1e32559c0ed0e252abe0768f70955742cc4c9898707b216cc2738cee82830af40a0905d13f6267c554c5231fe92a9615e884a9217242c4ed4aa1896a138a54fc9ad115a26cc4d288e90c562a560328e5d0462304a544c34f14ef0f0c4784a73856e01944e189bd137218ac090814494e318fc30a898114d7239415b898294d329a415b8ef694d326fc28689c294bb190c56a4a5981f609ca52ac63f15a9294e61a823119a5291e0ee863f066924b65ea8bfb04522f820c2c92d030928e61168c6a946b31941188d2e8ebf40b46854475890611d23adc75b04621d7a446c305111921be611886e945711ec6eb87aa943b17d42f7882c943317c42a7495988e2380a294c9b113420aec47444c38a52130a0c2c8f713f227f44a789f10c52070c0c2495792b2203a485c9a5057a23ba481c9571fad102620489031faa242a481c4050822240a507c4a109ea17bc28d4a0b8806121c46d48cd91a2228420188cc8f1317443c483ae81fb405c07dc0fd01f606fa503c9b120e626924f3c2b7138125ce398876d1b1113fe4c98fb511c913ee27d84fe92d7363431c85ef0a9d257630a82068c6715a43f1863292b3140427e87e88813283c47f84091425255e4ab8cdf06e233924abc37706fa335213ac2e91eae09d2490c59d1c8911ce23d847309c518ce319892088eb11d428d49319a5a34541b98d208a7b14f44a8448b92a228044fc848b13951b464a989fb14061b444e6491f92ae282c1838a0680df006c03742658a3209922ebc40305251086217842081cb022c07242698bae09a2313c567123d17663168626873f17641cf423b858e08ea449c567112504c609890b8833b01640ce40e5803603922dcc231126113ce27985b88f0b1e144c9476780261d9a069c0d3037d14161ec800f0a09253604980970c190bd600982f4855f0abc0f182aa840b11ec00d8204926f409466d426984d20bca0bac02302ea2cfa497c9bd13fa26b44fd86b3139124b64d689fd061a253a495c7cd07f514163eb85048443025c11045e58c5617923e1c7c3025a0e240ad482390460d0a245c3070915249631a85fc92431fe42f78342923f0b84137490f8d960812470c8e1121e241c48784071431245630c85fc921f23841ff840d1205238647f8a110806283a46fcd950bfd08e611c8fcb1bd122762b187d68f0b103c4c740af8f0a02bc497489b902e080a44ccfeb0cb23b123d0cc851a5a21dc68a473f8f421cfc4b9842f14e5225e4ee89d70866251a44ac22517bd224e17680fd04e9224661a8225191905c617b81710f1e0bca447d051045a088c614488d8c563682445c9ef11fa100c4fe48899b2a3ec23dbc03b0f6d221e64c8225188522162cd84c29103323c1128c3690ff0be4191487d845e089c650487b80b204b41b6487989523f0c7bc486790ce2f8a43bc03b217d21ce1138231185921c6113822f17bd21be815822d18491d7e3af8c4e874b02640b983a490d301043fb486784462ffa432d0391959218e07a802c90c3140410d475b8eb6341a42fc22d1889217611782311869216e1188ce0876b26a44d08997135a0ed44d3485993ae23bc20189d290af26cc47e82bd1405215664d8231044e3082429cf7519e1168609685a090a312cc2d0484f857622ba157c2e3055d) (ReplayFast.packedGroup 6 0x23dc47c88eb11e6143450586bb0d0a23b412c8cb68107018403e90c90c7e1aa42e185910152222c18590c7018a100c4f5850d01062fd434f8cb719da338478d8dbf15e50316030807d219218fc35485c30b2202a482687f909d6222c18590c70ffe2adc4fc850d01062fd424a869f196e0e34670825d1a762bcc3448c7a815319441e9838d1a6e0efc6fd80550ad9020e67a8cd10ca2221c1e98f7080fb018426284db09ba135c062808303ee03ac4d687e511d226bc0e585b500fa112428e8fb680fb13744d789b30a1a16ec26d85b510861f9426b85a3030e0a3c05482bf04fa1b0c03e8d2a830f268434f8cc90522321c8468d4d1f9208fc122801b049e113472440eb8ae60184062808303ee16d426d84dd0c7e210c0c38ef3015209e413e40a98b6a3bcc26d84dd0c7e210c26b86190266158c40e87e309fa392412a80df01d6291c15680a91f7d09f626b83e90d42176c13e8227120a322a13ec9051991061e53482790d3e3322086ccc9120a061c08641f78106031403084d709ba136c31f85b503ee210c27a85fb005200620fbc1fd19e20fa41188227187e325404782432019020e04180c500c2135c26e863f03ee26b43f288e9135e100c0a189a90b26203c0988573090613d46af89b304fa2684138850d17ce0a445ed41f78ae618fc04180c500c2137426d84c50b6a210c16d88f711f223f42868abf090e17240fb42db89ae13740a1833f08060d946af82db13d50d96534869f04f22f9a16dc143209a0b6c445433f8286135c26e87fd13f227f416dc30b0a1a2ffc13c880f17ce0b6c0c3871285ab0adc4de84031371020e062806109ba136c1b785b50b76020c4d785731366143442180c19e8a3382041c57300c2137406088f905aa16ec2da80c509ae136c26285a306de23f4421850d17ea0cfc1f28d5f04fa31ec041865b0e32105a19fc50d11e62afc50585c90d7623b2060c57305aa100c2dd85b5018a018426b84dd09b6210c0608803140227ac2b5880f02620c2c6af82db137e215419f83e90fc609548628a46867f137440184d709b6176c2ea89cb0d6e27ca060c06109b6137406284d701820e1485340c18b6a16ec421904d1116203c185850d05b6334c42a832d1ee201040cb80c10cf90b562b9806109ba27e42dd85b5018a135c26d884313fa143467987fd101e33b427d879919d2106c4f840c580c226044c788e50396031453582d50ae613744c889810fbe136c2628995067e0fa409985630fc625fc1e98e8111550cfe3ef84d709b617142ed85d5130a26341808ff085ab357c7b640c580c203141b78936818b263c03084dd132226043ef84d7098a3db42b98995018a260c40783d311560cfc1f4851d1f5a10b416a433f8fbe135c26d85db0baa26144c683010d6d0b561cf898c855b16540ee8a47049e390c7fb86cb0ac63f2a13ecd3b1f9241e2062c3851d8903062dd85b501be031406080c706ca291c27a8855201a097e17283e883ef23b435d88da8283027c3ad406183ee018405784ff15562fba030c1f704be0ffc80a806107b205044d889ad11d222b43178065127a0f0c4d3414183ee0ffc12f901500c209440a088fb11ee0ae44758b2711e60f6444f81cd0c5e239c19f8a7682830f64552827d04f22fec5f285511ee203e421f810d85ba3922030c061136226b44748a07135e18bc0e5825b1c9e1ca43048fd080c3018408688fb11ee23e415c84c90b5623ac156889e821b0af46af89e680c3018447d88f711f223cc26485ab09e2227c12788e680c30af482e89fb101227b40e586310242343439287270e56366c3a487511332215c31c880512a60c240a28061154a077419a824f0632267c0a089cd0a461264284820b021a14fc16a84ad06f60fca1ffc25f07fe07dc80a878a84bf07dc4d289db04be274c4d289db09a2357c4da44d191de07c44eb425f91de097c4eb44bf9abe34ec1fb83f9097e3f221ffc1f7215507f626c8cf083ef0ffc4c383ff03fa168c28790c91b7a197429a83d90c763e6c00786150ce2123c67787f9134a1fbc47789b5092a13442758fe50e7607dc254868b04ba1a7c65a46719f36164c42c465d8a1e0ffc0fe85a30ce22fbc67788ef13ae27640e580670c7e07de6de90c90b8618542c989b513a6349c33a8efa80cf00cc3a3804509521cec3a08d450cba07dc24280668ce3143c1ff883910b1143e1ff81fd0aaa127c27184b50ce2429c42c43ff83fa0ffc287878b10722382287c3ff03fa16ec2da873d0a6a0f6426a800f21662fc440784eb09ea0b6c27d8bf517ba2fac24c850f0e86352c43a8bec8e7b16d42dd849f07fe07f427184b5096e26044c788e5132218c42068bef18f2338c2a78033141e33c424c81ef0d1a35146e4886a87ff07f41ff873d0f172fbc677838119b51cf60fe83ff0e7a0e0c1bf8cde8e7b2fcc1be8be887ff0ffc338c5b50b76127c3c583e909b233c42a68a0e89b308c4113822f187e32543388cce87ff155448b849f1ffa138c1f484b50b6a13142e28ad7080e10341fb89e8855b093c59341fd83fa0ffc00784d91166261c4d288ef13ae073415b89b5218e127c15684d50f2e1fec4ee87d10e791e5e24f83e9113a04ca39ec5c50baa205476042ad893e13144d28ffd03f6138c4ec83e9096e17141568abf0f2e174c4ee44d987fe07f426c8981135a))))) (q (q (q (ReplayFast.packedGroup 6 0x83a15fc2bf11dd09fe1ec841f07860da2107c08300c2083c102827f0aa2392213fc55507a2018410782050106190c128827f047a19642a8864320fe0a4c18f8c0b13ae266c4e289dd0682251a149c865045e089c64f427d9e8a34641138ca4841f020c03083d104fa09dc321825120fe083c14985510a9239243ad82e5065a0c541a1865507ea1fcc1188d2f1efa304a149c3d90a6a22cc4a380a118ca30741498bd4855f0f6429a88b3128e02846328c1d10ee3162107c2510a9a1394724820f0eb50ab6068824c84fb018414680610afe190c19a81ab07b2018483f83c30aa2020c1e8855504ee0ab420f8251013e003c29a82af04fa404c605836906ce11ec7748ba921b2010475b82d5137a0aec4fd42d585aa27d4217895285ab18bc72e884e857f26d415d89da855f225c3d042ad99b63d142aa878a853708bc67c4293892a35fc2548f40840b08fc0c2823d0436081410c427f87b241fc128841f0401020e03e808307a2405213ec8f7113e236c47e87f511e107de1c683c906d907c642c8791081a101c4f44185847e3d2a090c63f148e0cd486d8254822f127c2da85bb0aea210a086c49f09c1041e6fe838d0ea613046b88d3681ef217442f8a5281bf41b469b40a99b960eba041c0610afe01f407b80df0152020c3188fe1202a23f4286829b071a1bec1ad874b1b1223c207bc0610afe02a420780df00fa020c3188fe1202a280c286827d071a1bec1ad874b1b12278a06fc07d1fc22e045de849f09c203164058ad0815302a44fc88f700fa405403083d3022a3f940c240c19b1236445b540a991ee01f47f0903f00c215fc4fc89fb1fb227f428680a90576357c4de40a984ee030203ec57b00c1019e08b810680c3031403388e500fa019c27f806106de24dc03e80670f0901ae06f80f680cf01f403080a900d6432c03389b1135a23a429481cb021a18e46af89a90b0e04840f882fb066a077445683f30b560d34262838c83e320144a0836f1e8a33e41b78f450bf617c468a8d19085e08c411389ab18b2329421283bf0f8d0436865836f10ae143441d827e81d714341878fe880cf01f403581f703ea02a4030806701d6201446d83091abe236c31c802f0ade15f40f88279021907c607c89050dfa3c246d68d02821b0dbc65d8be5198217c47888c71102e379469b40eb90ae0c2c286883b1a0e09e4086406780d609e4030807d015207dc03382bd100a254c184863903ea03ac0f881dd066a07f618c890483e315f440381cb0c6222f46868787090a1c944fa899f0df617443f6827d177a20b2075c953197600bc18c85fb0be2331c664842f0462089c4fa8c3119160104546406783ee072c15e81f506de215c28680eb18263814697838d1abe019c1df8dfb190d03ae7ec827d0df63c2a035c0a900fa0184075806b06de07a67a28cda80d7123c5f7836f03d207c447c8cdb00d63c4483e8c790e4a379437d829a83e307c40fe89ff1abe3c3c4f541fd83e2123c156863903fa167c5938ee91d8a091c5d9834283fb201431c8631052607f40e58f3f005e252c1c68309199e17c425c8d3683fb123c5de8b8109c238242a78a1d03f90a4e318829313d90ab6318848f1e8e2f04157811b1e1907c615689ff03e226fa156c1e906de0ab41f2869f196a33ac66d90991e350ab631881cb055a3cfc81789b8855b18c46e489c081d727ec47b89f90c5a03ac402894f03860ab415f8d5f13d10afe0e18f3e855b1d844de40eb93f227f4286883b19e102a603e8fe101d602a46af81f4815301f47f08d5f01510a6e1e9838d113e0efc1a68b6b11e109f61e9838d117a0efc1a68b6b13c5061613e894e815302a403e80eb1fc201840c28083053620142b7857d055a236c184879f07a60e3444f835d1c5e12342178ada855b01f404180a901d63f84030840f12a60c244038631071a0d743c3848d073e27d214dc07d030a020c05480eb1fc220ec14d88fb11fa23ac185850d0d66334c47683171fce236a14dc40f1406143467a8bf5097e338463d84a916450616054807d00c223dc4fc8185100a253c0e1827d87a60e3445c83bf069a02844ef824596d602f473d418593f203ac4fe892f10760c2c2868cd3062e3c240c241f793f60af447b41f583ea23ec15c88ea83eb0af44f340eb936226b420788e88153018403e8e051fc218e46c7854f1bc217c43e04083a18227fa03ec06106de168c03e90c91b7a020c0548a7119de2fbc54d869b0d1e338c325874701d631e2054c06107a2020c03e80a9135a26bc474863f0b8616444cb850d03ea0bec1878a55128107d60e587e50bda10cc21689411356061e748880e81d7431c69d40a98ae602a4041807d00c218fc86386a90b8629a42c280eb030e23e447e830b15c620cc83e81cd15bd061e0e582b7137e26e4090838d069a0fca075cabb11ed02a6041807d00c215cc24790c90c7e1aa42e18591015233c4117823107a6333c7b88c3e810701f404189ad11d2100c41c89a8810701f404188391ed9020e04180c587a20182041c07d0ae6020c2bb85730c7e431c35485c314d2413416a888b11e616143fc88f711f223ac1858629088a04941938a0b0d7623b42e482591c4613a42ee88e70a421dbc3b488f10d7a1b1c068829b05ae07d410487aa810715dc03e90c900c218fc86386a90b86222c2c880a90106) (q (ReplayFast.packedGroup 6 0x27c041831503b2056c0948d9712b20db41c68120842b3ec43a98d230499026e03081e5042a07640ad812901350abe1e98fb08137026c1d7427d8222043c109832284af095c0ce808300c236dc0ec83351ba2183c17b827d11120abc4c9893f130e26544c285b3060e3412157c2d500c109f61df8257033a01846db81d91b0e0cd46e8815b0c4a183c17b82af04fa0b56444829284fb020c13e8060855f263c4c98991131224fc4c18995130a110429081c70b1210cc74f818884fb04444ac887b0719097e1a6838c84af01840ec815b025200a410a827d04c1085612d82d5011e075c43441f78ae60c8a0dbc1d90c860cd20cec3c3036e0f6404180611b6e06748648dbd0c763e6c30a85930d3e085417c81f7068221bc14685730f7d07de0418f9b0b2616441ec800f00c207dc008801b03b21fda10ac0610216067404180611f360f6400781d91446056c094828d0b22203c2b98261042e0c8a0cec061021606720f4cc0b130d06760db83d900c207646c38d97033a0f441a088891c91067603081d904a215241e8888907b2365c6c3834102b6190c19a82e5068606746db882f036e020c60582ae836f0f0c030825b07b20b5404181b702163e6c2c883d91d5602442bb82e2836f01841ec809f01060f44090c1d91b2e056c4448e011816275c4ed88b313a2437470540838242020c03086ab144504860f485550106018412d8db7036e095c50d806d1b9e075c846812d069e0f2c10a822908f204841de82fb0216097c1d1826084bf0d944eb89d9128e2e5c4ea425784b609540ec853102b642d412641b780c2042c12f8061069e01b46e7812d04ae020c50d908d03d21554262837b042a11e409082fb021e1fc413083a10ae606dc1b2c3b906c906de44b81b68773392438983790f1906de0db89d686f70f4c12f4365931e264449f8b9713190d3e076825f83d21554041806104b6003c12a81d91b0e056c094908d0f560934258880e8137079404d826083d301840f4834f0aaa020c10a8a23049e097a0dbc9d113b206dc4a3434f87a607a21a3c1e50d4107a61a3855500c2096c6db825503b2090c0ad812903d208a40f283db077a0e7413041e980c215540ec815b0106095411f81e503d10d1e6cb80608683263c4c1898b1156261c1a7898885c7185c2c7850485b713bc2dc42d583ca010404781270899045e088810b022e098215fc99313060ae44c0429b865e0b941a140838aaa020c030427d81360eba041c1d90222020a135c9db136a0ae44d2425b835e36920ddc1bb135108a625a8830842b127c7fe420f870a01720f4c4d7025206e440782610a5605d610a824c822f05d419140839c0a363c31c8a191ba101f6088806180c215ec03e820f022e020c030898f11ca26444c984410c6207a44c384c904b633bc60887251f3242cc11e904f049e26144ca897f164e148c7f9898a83d3020c4c788e50396083c4c88631088201f403081e91f3208f44c28229209e093c4ca897f164e148c4c585871e2a09aa114c08311ca083c03e8117131e2644455907d0e521c4439286fb071a0d347ee8b6b13160d6c4c441e980fa0dbc0f48060841f01842bd83d9010609441e890b3131e23944558fe5132625fc7dc80bb1a85045e13e80610452045c107427d84520a6c10742298a9a083e107807d057e0f1403e820f057e03b42aa8083098a09f411442bf8106018413b90b316c6300a13ec98f132226240e58e288453241c48489010c62148429f8e370ea9083e041807d098a263c47281cb0aaa2644686872b0ea2007c2908205877e262203ec07d01064162083c54f0919020e030857b0105035613b80d51e8a300a06ac277020e346464182271af6329406a8b14820f09dc7a240eb85c60ac2041c061057e08141a0827d010603ac1b78c0b1a76238c6b882850fa6404c49682d504520e0465240eb857e083c030810704fa0dec18f831d01d637f425f80de83d309dc0f442d598ca34141148caa857f0d04083827d041e020c03082d5057e0dbc605828d209e093c83683c506d2006c16bcee7111d0afe15f82d500c2083c827831d05b50afe16a80610106083c13e810706820d1c44784f9049e086c1e9823d057d0b560308083041e09f40838341068e141c13b825506f60c7c18e831509160b541b78c0b07b60ee41dd824d04121b4426484ab1a2d0b5607582d7077e0d9416a80a11fca253c872894886f70184041827d068209dc1bd42d797aa319462c82d718390dee1bd87d3045a404a1bdd05f045a42f21b2c8bb113e22e445a8fe521c90d1e5f78cef18f2336c022849307023d3c11a892904a90d061d6810685b70f4c07542d7892625dc1a342d591f623dc44f88db11e2382c05090dc820f020c08382db0eb5041e13e80ed020d03ae4ec88ef13ae276c4ee80eb128d041e041820f00c20b541028293063a0c7c17d8107067e302c25f88e2820f0a1408342d5841e095411a8061010609dc16b808300c209dc16d82d4867f276445989d7112e38cc4ee42db851a018216ac2d5045e404a16bcd2f1826321c6bf8f7315890b56117905e84fb083c13e829b9fb21dec2598639141e153a13ec20f09ce0dbc041806104fa09dc7a28d190462316213ec0610106083c273836f04ee09f4273836f177a09dc5a983151e8a0a6c68c42ad8a620ab2107c0610af6) (ReplayFast.packedGroup 6 0x9a2061c9870612251a02ec0ed01de018407783d700b902662b6821480bb0f6402e83d307fd01761e9809900ba04441958029059e0f64250883b0a2a0dea04cc05d021e04440eb8103065600a406183450666093c16782c5029e04ec1ec83c502e2026441d85ef0a2a3d0c30f83b51f6214b40f44099a026080c7d8850e80bb04440878103065601740a782c5059e093c014833303ae030c1a290091a720f4c08881d702760f641e283af0ad242b404c886f0bfa0bcc1aa8545123d0176087811103ae040c195802901860d1419982cf058a053c01480c3049e075c1e983c500b916ce25085730b7a16dc421459d91c60934156893886ab404c4c380d519fa2ffc7888c808407080c1aa895880bb0ebc2b480991b56187c7a3805d0749163e30b860f141d09d62c789d682e3075c1ec82c5049e0ccc13a889302e109a6134848c876b0ed44d244bb932616cc4c3443190e632c213ac1bf01f609d21d1c73f074610c429e4405944212ea10bc73f042e29b42028a8b0e122a122c7c9d5085e251a2c3c42f13e516164ca8433131d10c6218843313e112c6412831484b712c449f42138482084a069c00f0f9e034c159425784ae096c4be45758c5611722b8c98d131e10b44ca45699136026441745338ae214cc2b485ef0b6e16f4250800f09ea1fa431987d704a915c629985b70b7a12841e888428adb12c418589548a9b172444645338aa20ccc2a684a10a6617bc2b88157071a12e42b7856c8ae315342f7855104aa0ccc007857105a215d428a81208aeb167432645718afe15322b6c00f0a2a12322a6c55108ea0a2c76d4545930a26544c186b3132514ce4b58fd88a5b0c2417e8944880729242018a4e8a531104222844714f90eee1dd90788a1f2fec67c8f1118fd13c64a6826089d31fe42e184d7101d1206314848088470af43024275812e09d21e5c3171d0d07fe29683ca82eb11440ff40c9819205d2124c4fd0491026604c842283cf079c3da44e583ca1f6a26cc7cb001d134646f80ae817f111c05f4145881a0512194c1ab065113064fa842f13f512ee5128a1f0862256a259cc9d044a311a10bc21712f625f4216897884fb09f446d43bb836606e41dd44b1861a0c244ca42ff85fe2612256c0131675127608981050059123e3978fee842f085c219842f1525122e1168890890f27ec4de82bb11ed12164a089810606268a176c53101a20bb223cc4f91cde1a040368f9684930924340444980e601c401642019a7634d4100441f8f8a33fc67c419383260634227441b802a3f3a20bc4a90a89101e0b9878284e3064413843ff859e139a1fac6071c3d085e10b8a9687e7280c4fd843312a508860cc8dcd0441034e36582a301a50a8614f82a105db0bb487481be87d329e418689708403196410084bb00a60ef21f2c8fd11ea10b447b41ff8bb218ac3188a9882d300a46998d3102263c0c0ff816887970d8444243c9893a2a821ddc09d0f990ee62a7877a85db06fc1768a5887472a1c500437b825a0fec1b6c61106d909be0b7842680430e9c010417182e209bc299868482e30bdc0b881b50a6601b21b6c6170c3a208a1b2c2ad1a7634d21aac203102e174c1018201105e205c00d801d0eb10d3e45e88af057222b2058c1cd0161037e06f89868127024c3564341816602ac093433f8c463aaa18ac0f90c8d0c1e3e9830717ae0df45e9430786fe0e0c62d42e390e2219a16ac1cb0f590abe2b8835484fb254c15d8942842b260410a89b284e304140c580070059096e1818a6284af0c3c1828966842f10c45484215861e25020fad03519c105e62198178833b3d1466641218ade15f4246411783ea14a206fc8b30142251a06ac9d90a1a2772030c64500c1020e40b890e80fb40c4621406d81f609c2030c06d010601840ec8d871b2e056c094807d01aa1f7c4c7898b022e264c20089830222042c4c0893f05723ab42fd899481ab0184085807d00c2361c03680831b6e03541ec80df1b7a17ec34f828d159a21fa06fc0df00fa018403683d908ea04446d940d580fa01840ec815b0252361c0368083001e035408bd0c91b7a18fc2fd84a10c420d0c08b84f90ff1035606a80df80da17ec03e40d581aa01840ec815b0252365c036808301be0354036807d05f601840ec815b0252365c041888920da037c413833e81ab15440364091937a27ec15c89ac80fb01840ec81b700da3744511807d107501b6030810b01aa0184041809114361a7c0368dbd1b6e288c31f828d0b86164409082f903ed04865118573051a0c8c0f2880f042e098206ac19d04aa02442b9806101060244864825b1b6e361c6de863f03b21704126827d1445026e1c18c008123095c0ce80611b0e365c048898f1326264449f89831316071c04d88ab049e25fc2918e4f07a6261a04dc40120fa1ca439386bd0cf6026c4ca8739063226044c282b92015026e2c481c7086606244c2831510322602048c091013601846cb80d5055e392206ac0ed0123026c03081d902b604a412b832f1b0e067412d800f04aa02442f887ed040e0932048c19d04aa026c03081d902b604a46cb8d870106096c04882151c9102460ce8255013601846cb825b1d56024406a85311a6a0efc83840d58136018412b825b0106361c6cb81d902b604a40ce8255042a048419183db0ea60dbc06a412180c2))) (q (ReplayFast.packedGroup 6 0xd4a044c6d90dbe352c38f8089086a2b3c2f08650886b110c2208434895f0dcc7994375871635b2023c447088a011c1ba8352891f111c2898f7e89070b746f443e18436123c32a847b090604ac2d043578b52215204dcc0b01360df4296409b81360de41bb8c068137026c6884337807a21a2103c6cb040d0c562868e1e85cb03bc70742c9873634d2137c39b04dd07de5a980a88393072473340839446044418a82c9010607da164c63f025637e4164861905c9020e0ec863f204e1854123818d01050c560ec863f0256409c6fc82c905be20ac0df88170b350b9641f8314853f393c264829e850302841848f928127024c431425d87360ef2092c0f900820a041f04049895e012401d8497066e3c7443b85d5204a3d1436c8509044e1b946a2868b0dae0d5c7ca886b1d120ae412e81250d7e3a9a067c23f05ca0cb419780cf010517b609882548bb725440508990836333e40d88d06841f0e2c10745d589263aa2160c6c50581174e1b6892a87a70f4c29945b386ba0e32247cfbb0535113e24685cd09ea17f2012c025089d033e0da848e818f031c06741fb81a207ea0ebc1d903ad0ca60da832887ff0ffc726459b80a63ac2295c319200d0ff62cd83fc819314ac064427183221aba0b4c11502d108760208270834317bc3c4418581260872070c0e11dd9025e6ff8f85030a025c15181a0803f036c3b6801e8b3b3c5c3f345458942146a2a1c2311269148e0278d6c8a27427437c450f808e3ce4791436186c2429a067c00f035e06e404580cf093a0cfa27ec8fd13860aec50141e18c82075203bc03f01de01fc03b806f007e03bc3b3843d1bc607841e584fd043d078656a8a5d0c26078227ec80514aa04547a344f380ba003c23587f6894710c43c6837315dd123e0d987d888f30cac030406d894601b222ac455046208bc60d4455990208b460f4453a10626ba227c48d0fc60322206c1b704a910266de90c912b90f5e2ff863708110f261b683f687770ad403043078bc62652177c08b0c190b5e027893a80d701ac24740ff80ba03fc39742cd8e161a34793415982b21d9a150c0ef0a890046017804b00220ca40c8844e832b00f40c782f5032a186a134c155029e0cfa110c82305fd01ee022807a83f7167469a41e18e1a09520eec0371e6a07ba0d0c331037d04fe0e280a11bb104d65d68131804e03bc030406d854201b2083c635093e17bc28985430f76041a08cc0e70341005e02681b90366074c331801708a9038e3158f0681c31cac0d28e2a817f078477f40a78c5e18ac51340178656077400b80a702d60662056c11505a1005e00b811500ba357c1684017802e0cac01485931255009e195822103f6009c00b81dd056a01741ec802907a623bc4ec86310bae274c05f80e301c204d4056867c817f093c01383d300ba23bc11083d913b218c415a85d713a607ec00b80bf02322c84098889905a102fe01383d3078a27441ec82211336017447781cb03f626944ec86ff0f720f2c0ae816b13aa271407782190b96261c2808c2305fa2aa409f80be8443009c1eb83d313ad07ee166864503f601741e9901483f719141618027056a0f4c2e941c3838618c47f141c393f218b44fd40e380ba038419487b081ab1954177826909fa3d0a013c36f002e077402e83d901aa139c166802701c619f2013c0ed056a0f641b780d509ce0b1c31e802703f60b341958029049e005c0ee805d038607c4110886f07920e9c1dd422186de11cc11041c3911e1d6c23c84f281ab0ccc195824f06de005c0ee82b500ba0f6407780ed01c6035416382c30cfa075480a850f1322264c229897e81ab005c07780ed060e038c195901303ba0ad402e80d5059a19f431e822d004f01741ec88e51322260c4c7811f081a009a06ac05d05a20454076850f00ba0f644728991130624fc4c981c3082218b4817401787ae004c020824f0656148c16b801707a601741ec90150baa044c06185730b66225c06a8d088bab01740098041007e093c195852305ae0f4c80a80170bb623a408985d511b5176e009804105ae00fc20689ad0226253c2eac3090b7e404a291c3d3049e0ad402e83d911ca26444bf89870a460f5c4c7840d0396009c727811f13260b1c4c145d380ba0f6447789d9136a275c08f8026802f005c009801100cd0b5e16b875a8b8b0e147c745c190b630da279c4f3105116f68258cdc89ef13dc6bb45b1926a336a2b6c613122915a66a080d68acb01fc03044bb896a0e1484041ef806e07ba03dc0330d31007629984bb0a960b342734015802a007403d4545859601fa25dc2cb097614cc03f43fd86c20ff2296c37f0a5914f60e284808a5b0dc460744bb875a154416585330c8a0a2416182cd0976143c16ac9d711de276c16a89b48a1f404c1168306897742cc25d80af182114065e7822d112913064c1899311ca0b544c744859a3e34bc1bf8c1680d7017403544538a463d7a1ffc50104390ed66998dcd0ca90a7e30484528273016409c41e9853e07a21cbcfeb026e07a60f481be83f312a40fc4355855624846fb40c38186269217fc4b906d50bce260895285d3379c2d84269812e43a4280877c8473021c1cb41e38a7a251a02dc1e300b600b2101c4850a5a0bfc49f41e9812e0ba47c68a5880bb042c02e41d7858a37a472386110aca08e419a41719aa6) (q (ReplayFast.packedGroup 6 0x171420383cd14dd011e0018039088e110c22283df07ba0034078846d0ab20e640238b47169601e425d40478072110c220828b1fde38340be85e108721682004c04306fe00245da8f1d0db21c142ff83751679010e004800306c601640218b99176a0e1c023404380b200241b1801102760e2c021405980120d8c008813b00062b0c5588385008700ec001803900862b0c55880790976016203cc01b00a9010e0018ecf00a2011c5c7401180220dbc1bf8043007203b4023803b00720ea402cc3ad156a0d2c563405580b201542264047801e00e402083e3000600e42238443088a0ea438786d91a961c141ef800d01e20e4c01680511715010e01c804100062e3c55c80ef00a20f8c007826100f1004622284410c09002600480390076010c008828d0516039c03b876a80870df42498445088204ec38b83488023002401c80410022228c01c400986fa002455c8f1d0db21c142ff8089154d00261be8493088a110401a83490dbe1c6420a813b000b124c01a83490db6192c36f871f0dc61a5c36c87050072027c3058443033e069c3018445088240dc54d8277000a0f7c1ee800b01e211a47aa90c51fde13340be8775086e08bc5b3400580722abc5b0822f06c1000e0018005176a00240218371095e1b9436c8f1c808700145d74003800600265bd82d70de61b9c021400380720ea413180090dd21bd400183711786425c5d040038dca1b6402386e90dea111c221800308c60e42023cf3b1755002601c83a9098a111c2218445008e0d64090837106a60d44004800108c20d2436c8d4b07262ad40628b0686c703b401c436180720eb45dc42d780720eb41d48b87212e2dca002c2d7000a2dea16bc3610e0e1b9c002804386b22c0416b8f3300862e0a16bc03906de0de416b8aac86c300141aec5ff06ea2cc2044c69f078e2412002c447088611141ae837106c20f7c1ee800501110d8622384450e0e193c37386df06a20d4c230846686bb0d8436c86e506b90d86221844506c20f7c1ee800508ca35ca1b0c7070dce0d760238359095e0482131c3ad0071048601c8abd161a2efc062c38b05ad022600584651ea60d4a033c4a10bea145425c848c8073019c3228039084a109c30b81b307f614a41e1858f075d019e32280390112111c22184450882220c5428a7f00ce0f141e183af151e128406290bb022236ec8708fd30b0618741b18512818b1284221844111b211145428d5f14b629bc2238a7f1266019433f8a910ad6429c1b0836309ca287c76782251545019e22184410c8a111c1df8a7e8073110c0cf8603088203146af864500720edc85390e107ee0fe430b81b30852296c5488933205e0efc2088a6e807303143228d5f088e110c2208a5714fe21b4784839f14be10d41e48441088e0314322844314fe3c2452f83a1073e21b46af8a5700720d7c1ae8067101e048420e4039807219140efc13107b503163228443088a1104294839b150900e601c826307aa0e6c294403987aa0f640078447088611041e883c314fe0e7c01c849f018a165a01cc441088e0f0c2218a7f1e12297c1d0839f1abe295c1e88a6507b2235c0078535074e0dd40ef80890072125c58986dd0e8a35bc21a837b0ba6249c01f80651b962a8a21ac447088216042bb857d083b290454086b31505098e2238443088a110454283cd14f500e604481df00722ee45a08bc3179617fc6df8262878f111c221844508823c246af8a8514f60f1c5334375920a1a7c2238443088a11047848d5f150a0f0453d41df86ea0dbc0448b7f0a5a2e0c24f8555083a2c040ef8b731db21bdc379871f0dce0d645b784b509be16ec2da848f170e10ec27a86b883bf15545bf843503be13dc5c341df8aaa127c1b784410af2137c27d85bb001e08c40ef88208af3155424f841d160212d45b7857906b113ee2aa849f06de137c2dd85b509f6203a21acb59074e2e1c21a909d0e41152e2a590428a5b0dd45bd8383155a0dbc1bb8b6f00a2166a21dc443088217842fd843b02fe2d62289c4a10bea14542f78220891f123c5b9437586ea022422384410a262e1c118852c8b3700fc6b64513888e1104289852d94220f045064513845a0894303437581120dd41c3859b155a144c2ea852d045a08945c3860796b2237458d45d5870e2ab454d859a8a271a346a58ed916e60edc2238441079e0e9c5c38231142d0dd61ba8b6e886b110c220817f0bc610ea1bac43500861bbc34b8f270a262e1a021c447088a17541a98aad008600fc1ba44358c0e10d45c346079706144c799443597063ccc3778697165d022656c843515ba2bb40448ae5088e110c2228f1d0db2352c3828f6f07ba0f7c569846d001a241434f83991e12357c57083b714f510d621a86e50db21bac3278ae906e2110c2228ae507ba0f7c2328005069110d621a8359008e2b2c7c08a9c886b2ba42238445088204ec3038add06e210d420a846121421c52303cae915da04ec22284410112181620a87190dbe3c72044cae906fa0dfc5788a9d007602222ffc55d01e63d9a131c37d04c5022624f8ac115c20d2c3878af50a9602222eac447088a3a6a138c04d009609c22d0c3a9174910d6223844508820dc420a87150e321b9436f843486970d2c84b4359888e11141ac459b870a2e0a296c2311535144e37486f5074e3b645b9443588ce) (ReplayFast.packedGroup 6 0xf6445e899312a6028442583d513f6405407180d7140619a4333857f0ce619ec14089b0831b044c1ea810b03a6063432189cd03a6264c19a82d104a2357c4cf8fe10416327c79283b4828b40540e189fb1dfa1cac33582e700ca0512173c8f911f6132447742d991f222ec03289d8854b424c4d242a382420c6a0c6c18d07b207a63538478839f07a4118822d17fd03fe05581cf031603fc2794271807a074458a8271005905c6836865102e109764098c5e844b37a42cc86a4828731a41128cae819718fc077807f203a155407783db08e601fc00785770286203c2b98ffd0196097430682e7144500162a38004853b164426a84c28467053c0aa81be8023053400841639b361b1c0b140dd86860d1c6de403b8076122c42a8551007622041128c971aee0e9c2758c93192203743788f608077215461083a71876310461b849b007635cc36c8d4b10ea30f2114c251164d088e12785ec842f085c0d4c223035222aa111c24f1155085e31581e380ca3f34395866b028b07240d2814483ab172412c830105b104a682d8223045a30b206ac65906560ccc19882a3054a0a7406a85ed07a20f5416282c720220a4a06ac23f01aa1e92047c05d081900b60148ddf011e062c0c881e7005a1e9412080f4824f03bc072807e82131d7c1178a3881cb06dc6d7805d07b6076419a861301ca056c01f810903aa35b2084c10b03b206dc6d7805d07b6288c1db83350c223b0c7d8823281cb36bc0db805d07b600a40878127073a04a409681b9036e36bc02e83db03b20cd430983bd06d611c4072878100521fc432883ae81cb36bc0db805d07b6076419a86130c1e288c3c08029075a0ea419b80e5036606e4094812d029a0d04215830f08ee078c11982170452134486c901281cb076419b805d02b603940ea81090e5e00b20eac05103a904260558108866f004c19b430f80ba0c3c4314233944606dc03084e703c6076419a86131b5e1e0402e825505ea3b741ed80d106c60b24010841f18be24c420283a3046634ba1b1c05d0f4e0182187c3db073a0ef20f1c30f03c6017403082f501be3b74627430f83b20cd43088daf144636ec7d841e38222288c3c0836303b20cd430881b71b5e288c3c0830f00ba36ec0f1430f9476257c1878a0883c72774186896d115225a40f1896f080216aa1b1c3e913610d86219858a84cb0994098800f04aa1fb46e881af04aa03ac12642658262095412386390c420992136c5ef04d90d7611f85ec812b0254130435980e201cc3914185829e05540c242978b620d6414b885286b303ac1d68c95187e08942d8429799e203b414b822f162a333a029c0530e050b2616483da84e709cc3d44353825a39fa1a8c34305c2191a1a5c17508b90a161428f8880cf163c2fa862100cd020639780810e19007e0e6801e86931ecc3d741dd893208c40ee40b581da02d216bc247208d09b62fa8342840f189c136820684bb12d42a7825d0bbd01de03b8e7682c7057c10581628507100483e427383b204b416787650f8620e20c7c03f155e039c1f5818f05dd06b60e690e481d7154427c84a10a3617ec098855109f2128428d806104aa08fc0f28dd10f0206ac0d6876701d6087c34f8dd284c7280c4e182b9136501562b48e0a8017098c2bd80550aaa15243f4832b059e15dc005426380c20f441ec8fc7049701fc0ca81b6846f18bc2ce405587860f4411b824b00360f6402a424b86d20d9c238847b0af60f6400782cf008201ac05585d2846f0f441e1806107123e6c866806083e307c41bf837d182d07c668f8383181107a65ec822f17a1075602583bc820f15842af852481f702243238023020e03ea0e8c08f1db906a61ec85ec81fb0a0c0f480fc834f409468a419f8552092a0a1c49f1091048619080f0820f090410c40f18ac6074c31c83350a560a0c082827281d3350483e40d381a617d42fd81d1004e0cd2069c5ef00ee08dc12a85ef0bea01dc1a185fb00521fb2062c05d04a901de1d385fb075a34c4014855f0bde019c30e83bd106e38f42b9810b094214541b6885102623ecc2998077071902261218fba80f3053c0a6806080b717bc2fa81070771000e001868680b3000c0d440578006194a029c0030d05010e00187368073000c39940358bee17c41a14011809a3b3a006c39f06d9002e30c85b7008201ac19483a9032200340df83bd07a2154403581050c76075485383d90082186400780ab093a1f3c02b873512ae1c34005400d8aa201ac0c8863b03aa429c1ec804106521864007808b018e200424e87a307a2014c39a84b101a6002e0f882930f2900262b08236800b127c310848c800701e40018385096a127c27185550007000c0028009172500160028011001201645df803907520e0401a8447088611140218af3206e1b6437186db1a961c1432f864b07be0f74006800b08da11a403483991b8e0af45a54043973e010c1b0400580b200440048bbf007200240208381000a04ec0aa814f01fe3c44311805b161900460048abd002201e600480031725004601c80e900210026004805996ee0b5c37b864f06b9011e0cb80290439010e76f86f1212d004601e907a801300e4076800f0012127c008804302860dfc09d80390082000c221844508823c7436c86df1a961c1438c871f0826168c0238b8f096a0e1403c84df0976)))) (q (q (ReplayFast.packedGroup 6 0x96a063c0c700b20cac1e883d90ac9031e02c81d304a2002c1da80590c7a154400583d10ae621bc055c98f11ca265410b898680eb074c0238dcc80b319144fc8131117601d450080590162264202cc059022a254202cc95100b2009c4d780ab057a042c47c40ab935e0164013864513f204c445d81cd015623e4207881f099626fc6af89ea8157042c4a84059932201d4500864513f204c445d80c90162254409f8059034604044f083db018e017c0308047075e0f2c6e5847e80b304c445d864513f201d4500899101622544055810113c20f6c08a89af039a031c02f810b00c223e416389bf064e047c0018059013e1b3c1e581d51395031e32289f900ea280431581311176073426c8731127a19ac3958f0113e63a440b780c702263adc82b4101826222ec32289f900ea28044c880b112a20efc03a8a01026222ec32289f9039a060406d866b0e563c0408041818262042c16c40ab80ea264409888bb0c8a27e450080b112a202f44f080ab085a0402055c131117602f44f08075132219144fc8a010162254409f80ab020309bc4f940ab8c8a27e403a8a010c5604c445d81cd08b61c9438d86c7017a278405d899d0162254426c8d811c760e3c69a80ab0796272c1138e4a815702ac10e40b1886602c2064c99100ea280409888bb0c8a27e40e68507019204044f98d81027f280418584528203141c064807520da13640c340c9932219144fc8075140218ac09888bb039a25442ed843310363b843b989f313c238d44e540758ae601d447c8739026201d447c81010216254432289f9117626bc06481811396057c0cd89910656018402f813e8337272c4d780c902621e0412782c51b5626fc76385d104b2161c65e41818632099c3c0410180ea23e4085807511f204c4322802713f227642058739135e22ec0e18efd0e4e19ec0e689510192176c11b81a303010326184899080eb01d42bf905c80eb15fc26c8131027601d406488bb0bb626444a8864513f2009c20789af06120a5c32289f909b204c409d807501922544013840f038622ec0e682671396057c0c08d991df9032612a8639022a201419082d107a6099c082856d1b56191c2be85cf0b9a07dc6d840758c8a27e40e189d9026222ec7838e5d03b6176a012c5210c620eca011c75b16a60a4a00cc06100e6093426b80610106003c00c81011456066a00cc10b09b6135c03080831c26003c15580230192009480b80190ac20764511807506450aae0308071001e0982126c061010618fc038824d001e4324386802304c109367098408832708d42f38093049900be01f8fa7032600ba154c41b1d9e064c2d3428192760bd402686c881971554065417382e60d4a13fc5151ced09a602383ca84cf14cc295424f8a66099201ac2350bce1fb401a41e19c2e01820cbc2bd004d060e19580ed808e1ee204ac15b00e20252063c63f059e060a056c0bb04a225fa04dc05d04d1011e07680ab032e00a410e80c707a2078402380ad0322062c08581190136042c15a811505a23b1401389d711de3c3c4e940c7808e02b405581910316042c08c8197005201043228115043a0b443f087cf018e06fa023c1910316042c08c80ad0c7a002c023824f0fc1011e0558046849f0ea469a85ec815b155405580410322062c0cb80290bda16fc0568801037d02b608587cf015908ce2d480268197032c27341438286089c1188c2a844b089415841b18362313a111c3d104fd087e117902c81970e2c0654031861a00c204bc4f9012d082e073876a8243034c09041e981de41ea0acc0e702b107960208328832b04c47e341518672143a00bc151002d06360958354830715dc274416b81ce06520b1c1e509e1058613382aa81b31e3c15483508013157c004407788fe215203ac05d001e0d64039821305f1009e013864513f5009e4c9802708a201d41f98a0312a601dc4ff83d9117a02c60588ed303460364393407780ea280c013895304a6264a03ac99300ee114401380751e120bca0a2c0a11c5a038e70c8e9880eb01d44ff802712a604c445e8e2f061215fc4d84077804e2734228807705e6174409888bd01c6278c1cd842481c701d44ff802712a6264c653899f0142114403b82f30ba215f40af8325038e201c05e8d9d1d32000c28386650cd636ac37d872b0fda2dac83e803507de00344f64077804e254c4c9830300ea27fc7178223117901d61ec88bd004e254c4c980a1038e11441e189e31d32199c33d807513ea0bcc0b0818280eb0f6445e802712a6264c05083c313c63a6433280bd0a2e18d42e885fd05f614ac4e681630415009e01389ff01c6297417d86430d7641fc0c6402780ea280c402802700ea280c1908077100a18e4318853503a6264c12a814502d605b40c581e901a621ba0f4c243043e173c1a14145900e066405980ab10020ad440381bf04661f3447d85d713d901d60858075133e093c45e81cd0c62264c47d8145013e120472e89e3077e276a0a2c075133e093c45e81cd1326143429a845103d20c5470e852113c60efc0a289da83d3074c21689f502de1ee408981e880eb264c2868e23139a05b418b80750dfe22f203ac075013e0f2a071c3d10216038a105c251133d038e47d83d9109601fc4ed82b5117a264c10583d513f6038c50182510a2e0c8481081cf0f460b8a105c8fb13b6) (q (ReplayFast.packedGroup 6 0x67424a85a91d2e31f47ae8e830e7600046a281f9051e0a4434f8cb8821f001c74b804f1f52001c67e8ccd026a16a407740fd9d2e33f2044cbf7011224d40e781550a010226044827700ce0182044c4ab17ed01b603680610afe0f6403680890f022014707408984a2025c03683d501aa15441ec82fb063e0c640fe85f1011204cc59380fd031a1d9c10c8193034213fa07ec06d00c10226036806100da0f640c885730aa2025c0368251065a0c6418f82fb01aa0f840d082bf052e0224078c10f03d24382044c57307a20f5a036c25101e20cac198857f0aa2035443780890c6a01b413f844a80db37fc10d806d1f2d02262938089049203f47cb40f1813215fc2b9812b06560cc42a880f1127e14ac49285d11abe42c40e840f18afa03541ec800f0aa203c449281690b9907464c28027131a263c4c085e91315068603b8e49046610c20c8c3d10ac9056e105806081ab0f641e8814b05ea0354796414b83420182095c09905a103560d0880480ff0f544c380d500fe0ad40ec812b00fa056a06ac13100fe0ad42b240bb826222cc4a389d70162261a03fc191021602ec0c881310296357c2b2807f0c8618042a8891d03a20a9419580d506160bf44ee82a31389035614785510a6a341c12885551a0a12440ea80d50eb50756682887918fd07460de832b17f5052e0a58a10837b15441178c12817704c42b982c70106074411482512166238405d41918322020c0de41d1858e002c01d85950c8609442a4861505362184175823a837b064416381e08323275c0c8894681c303847dc4191826222cc0c890150322052c05081c7037a248c705872b0cd639e4128890c837b009c7dc872b0cd639e4128899a829704c405788ff142642cc317814a832304c404c81d9036e09440c8898703b204ac04c833f0075064609580cf090619520c5c121063500862a883c100410546117822d18b9039e043815080830074030402d8a820ffc4308eb4800f33ec016809f000e334400e8d0b043e24d2016cc53000e06846684007856a0104685802d19f6001c43e893480830eb467d849b0082314c0f786950dc2126c78f8c5280830074020406f807e039c140806f1f4e042c0a68153067d01060758128805b314c685854319f5001e081813101d6377c0168cfb1a1606440c5800708be409410f810300c100b6020802c82c3042c0b04193852e21547d1416187a206f20a1cc330462332a03ec1d102c201f40de83d9007e00440a9828d0c3606d40a182510fb20754135414387b206f401f906b0216064c0e183d5001e154414e8573101e0ebc28181d5112e050a0eac1930aa239242aa81a282c306f409581c30d8207440ea816103b609440ec83e083b7070c0de8771051e064c2aa85510a6a076a0eac5510aaa070c0de8e470c2237a43b8828f03a2064c29a81d503b710c41a4878d10d6351439d81db20923d6a0edc5550aa2070c0de87710326128a0eac1d901f70b7407d41d1836e06f20e1c04f0b3501f60c9803b0aaa070c2a8807d03a2170461c83730462339a0e8c5510b82070c2aa855100fa03dc06788410a6a1eda0e1c3d905ea154442a80f71dae01441e185570fd506f61ec807e83472bbc1be843083430a2c033419387b2092a077c03f1ada009c7d380ef219218fc2048153029a006412081928337042c017411382de044c75b4187813e1f720bdc6791a360e046874177897a07ac0f6803718b5056646a88d1085a233a0aac01d01d5053e1fa85e4825f263c28689fc821b10648198179085e2552083c4c9004d041628b801d04c903ce07981bc8207039c13840dd8806246a065c1591e59024e7168ecd1c21017602e800f01a2024c15640c5807e054c02e906b021642c40658319018a0b2412a40cb82a6055c6e840c5802a186c17a817a801301740858153029a0cfc0ab800f0012039404a83ae8013288c76d80091075006e0238fee8027006c0098fa6812f025c02dc17700b6032c04bc00500c1016e04b81d900ba003c002849f018a016c6e8863900c201e42f88071012a15bc2a781630a0a0432062c49f022238140838582812f001426b84dd0b7616d402e82550032090c06e40058b7e155427385550b7e025c002849f09c22ef46f2805d001e00741c583bf029e040c08780c5036a083c40883a5011a0eba062c10f020605540858345019a031204bc2cb000901d61498ba90eb500a61498f250eb50016145832b0b7e001470285bf1e8e25640c3400587e20cac01480050b7e007424f856f0c7239dc6d5852b089e241425b82d1056604bc2568fef077e0682002c32b051616fc24f807509c200a42df801d000a025c7a3407583a60a2c2df82d100ea041421f804702d1061e0148004830b14846c98e3e812f39dc2254067808e026c035401d8c8a0f4c03385510262095404b8333048e00741ed83a703f608042cf82c70309019e098855104aa0f4c1ed82ad0a620e9c69a800f0942019c32840bb940a284447f88c1142a02ec0e58d430ae9061613688348303014417f40058aa6001204cc5510216076402e814f067e055c16583d106560b14167818121561a7c43780991bde261c10190128133261c04c9012830307640a782cb04a20cac32182cf030a19541f38e771e8d04fe1e1879482030af414b40c981ce074200fc0bd0a42007a04cc2150132) (ReplayFast.packedGroup 6 0x2154812401f8c5a007c2d4893c818b01c40b140b383a60c841d580d30b9e0ea41df8ffe815b00b40fc8a4f1eca2912053c9dd0a1a0162052c39b00f9028e2c48e0b0e521af40e682b9024e0a6409184c70c91026608380588017002c062405980160162047c00b13210236005834a810f002c0ba40858016281a041c00b0bb101fe005835c80fb002c0ef40758016258a036c00b146101360058a428097002c0bc402d80162942014c00b1495006e2f6800b87a2006c005804a80370184005c02905420264016801b07aa002c2a8832b0aaa1304084804d05a900b61618029805200b4025c05f00fa006c1ea8027130e06a44c7840b0c5e24f41e18988805b0184014c32b005201fc016800b0aa2155408480e91c2e0132016c3d500da03a4055402980da03a400d812b07aa002c2a8811701ee02aa00dc01b0656025c0ca809900da0f5400585510a6a031c05d80ab009a042200dc06107aa385c03e825104e6020c09f400b8096155400540118512006a005c061065602141e88087042e0f54005901504a20f541e8806101aa15441498075005200b423d8269002202ec111817a810f0f5400583d1010a03542a884790112023c04680af010e0c1c609408d8aa20232047c3d500160f44042807f05a9023611781f10379021e06a809f131e06a405680a70fb9021604c8060809b073c1c1875a809705841e880848077018401d8131009601340098242807702cc01d4085a13e3cb201dc0611e5a018404682ee806f00dc01cc05b00c100de0308087007201840208ce101d62f2404f8037010a023c64780a3046a00ec38040a3814a023e027823f019e3e0c0478012810b0214030804119c2335c27680eb179231d40f781dd035216e434681c50a6a35146a585ed1efe08d47ca871c810b01841d480a3191e0214052c2550bd902160208ce109de0ea461b808501d608d4166820c807713bc0428235041a1c2c3a186a30cc209dc052877702fa17841868ccd06460cbc19682e105be00ec10340a3875230dc01c8f8b199a33740bf81028073018401c803f075230dc659804119c2337c051868d01b604d435883a9186e03cc11a90ad191e336419e8af881e71c046478dcb05a603cc66c40db875230dc051868d1a8a337c09a8cb3008233845e4827704f6333466c833d0aba1a2c5aa84eb191e37fc42686cd215a183463a8235049a3e541c38cd4814701047938ce08073018401c808780de30da01cc0610082338466b84ed067632cc0758bc919be2d0c01b80871e4e1a3434a86911a9619843a28f7f047202940518d750a2202f42e381c501b614e429b871d0cca00e4253855b0d1504d625381e919a9040e030804119c2178c0758bc903de1a4c3698313062209ec1698905196503ae08183ad01d5040e2e0810303e904a66b881370b3e04a42b384d305da2c9a094c59f06863e84762409381260e3c0c383ae824f3964686860905d103fe264862d082203fc3ab8763210e3ca207fc66f0cee07240d2814881c7038c5b5404986e60122059c0b301fd049602381248137042c04d40d381a64082074c099036d0106322800080770a9c0cf4021879e000200cc1c7038a0742000c001003a006401082871ae1008600c8111004215440d3906d1bae0102010c00100420074774836f0aa2069c2a2839f007600642bd80e9034e154413e8059090e13f41298f7a807703a40d3801904ee00741d681550076101400e83ad02aa00ec2de40e9822a0062000c0010031014607487e68003010401081a70aa204441b78277026a141c08a8097094215ec14682870ca205c41d680511f46000409481270b52095a0d3c0190aa200740d341358aa2007409a8019034f0c7c13241358aa20e9c83684a104350366197824701b1049e00e80eb81d600ea082c9a703b606b44d640198aa200740828acd12ea049c0208135003200ba093c6450041041600e8061003a04142a8883b144629541724051911e10140d34021803a0184130810b024e0144010855108ea41b42a5832312ea15448638acd1aee0a1477c81b5145617b2028c11104c100862a881df026a049c2f985f90a2a1464010853100a20882130c01d03c1049e00e8126818b031470b425b885a38ca05dc0bb13b9078e0f18f18804314c40688020805b42b401642558aa214d46708c8f05b630da098c03d1f4d003e0078448804304c4010415982620562089c00f0225093e0988fc4849b04c41544095801e02520b9c00f02e50066098801882e3003c0b8424b801e0d62040c13101010036007800c8493003c227424382621132110c00f0441005609880148477003c130423782621cba06fc13101bd08ce098834e845304c419f42278262233210fc1310879087609888328437003c3cc4219801e430a10bc131216508560988fe4841f003c3f64201801e11aa0fec00f0b9907ee09888c683f304c446a41ed826223220f5c1311141076e09888ac83ab04c445241d18262230a0d0c1311161067609888c4832704c445a4191826222ca0c6c131119505e609888d282ef04c445c41698262227a099c131114d043e09888be821b04c446740fd826222da007c131001d004608689f702f227c2000c10f007e001c09880fd003a00041b787c506fa1f54008805118fa16a48698f2b01d60eb434f813b096605dc1608cb88003))) (q (q (ReplayFast.packedGroup 6 0x1040f0806101ca05ac622810b01bd00ae032802b005a168c165806d8c8a4052032c06500d600b402c862d032219144eb907d039a1ca47fa875d0c1216b2035c02d0b460074135890b03ae0344322807c80cb019415a802b80561ce40f0402b805601a607281e080570c7401580ba80cb15fc4ee8041052e0cac683875b060a00444e2404f8b46026201ac01d072e0b42016c03b005a00d402080970346392201ac03b009e0cb419580270c7e00b404b828d001a03ec01a85c300c201942c9818080cb0104481825d04f208c40a18cc906ee3312027c04f004e065451181e0809f00b4020804f0076073c3ad837f02a1013e01680972025012e0208c47046233f2016c04b004e01942b989dd0036420c11a800d0616013c0168a54809f025c0ca832b009d019601385730175013e020801d0ae6001c04480a719021d1c6a48ac480570f04015404b817e009a015c0df00550076025801d00c1012e02781c2803b00ec15a801d003608fc025404f879e01fc000803b0096013c72485a900d5013e032832f065601a402782d7004e00d44ae406b812e10c2034c47900cb01fc000803b10dd003e027803f14ea003c6b6404d832e0032025c86f05f601da01dc03b00ce012c0f2806b03a60464030404b8216076403c822880770a2c01d402b928e01644e889dd0a7a0642008c01102da06ac0d9822880230044030802b03a6042c08c402b80960044030815b0192076401582f680970044030831704160bbc127401184d200440d781b904510046134823701362bfc008812505e1004e0e9816f0306018410f801304010036322800c808739dc2be8248806b025c6de40259c221c9c33d81cd0311008620782bb08ad00364c0805903b6010c474804b00ca003402689a6801b00d42b989ad008600343e4907d0e5619ac0008025015a3a62006c04b008600844d6800d20fa1cac33588e900ca01344d382311d3101361df89a4801b012c02f8043001a00d42b980010f3615bc2be8e77012e16cc31c82488097010c00680350ae626c44d6800100961e6c489840f03d639dc0e683f703d60d341ad871d1221012e0ed800d006a15cc4d889ad0002050402a404383b6010c09d800d006a15cc4d880210a12142c4d68001009641f4395866b028201540288e99006602dc05c875b0d6a01a40268f590cad01361d48d12809700d4026800d0ae600043c9807d025a0ff42be81fd1b55010e00680350ae626c44d6804b021604cc0e38043053d012e4d6800d006a15cc4d8840b099207340938043856a1e02014c0bd0c62024a010c04b0042010c4d6863100521d541df8d89148900a60fc80c70051012e021804b009b00342b989b1135a103c0008e77037623a46d5857d1d86173c10c404b80860efc0824043801a26b400080350ae639dc021808503da26c44d685ab03e636ec3cd40438ae626c4264840b0a761d3c3aa875d0e5a16bc68682b50382374201ac021136500a61df8a44804300842f0802903b5008628689ad04a617841df8021031a04cc02185210276072c18a8ff502b2044c11340218bc200840858034808726b41298133021607aa01ac02900420efc286800d006a012c4d88a5504d203b402140358a1a26b40068305006a26c4025c9ad11d2103c0824035839a00d418a8521134d00d652a842d01da09a451740298052143401089ad0c6200d4085804b009a08b4719404d935a078c51b404b935a00046348a371cba3c6201ac02900fa0ec44d68001013e0ea401a842d135500d62868631039a0c5470e8d290fba1de468e851f016e0e54579402980fa09bc010c941135a39444d9400d935a0bec014817d00b2094c00681f9064638bc2178a4d1c6a1504522838f02890036006802107363e1a010c00d063226b402c863100520bec010832f065a0cac17d81fb021a057c2e590b708421c941c786c71cd6392c0ce82091a6a0ab41b283bf0252238a006c05900520bec4d6800d03b60086717842f13550036014800d0142076a006c1db135a0034395866b1d32269a006c9ad005201642b98319001a00840b28144804328b46538a28801b26c4141832b00c2008451e80350afa0032010c05f13621ef400f8021010900a60148075065600b60cd8060805300a41958941100a26ca014c02d00520bec4d685e10a1a360402589611c6a0c8a025c10b00520efc19581e0805b26b40e681da80530cac17d8029009606340998521100a0c5c0fc81fb170a17243a687490bb900a60148941134e016405e89ad0c6205bc1958805065e042c213838f004a12240c284c50a1a26b448d80dd081e1aa44d84029935a073419582fb018a2504402804300da0134014802d0b92059c05e862b1e0210b46c087250fba08ac7714043935a010c522825b147d010e29080c70eaa010c5c28a4c818f26b4000866d0daa3a6471680ad813e38c2021c0bd0a4226b431881cd0d9e1d545c28d890a7e20f4519850b0a120c940b385cb1c963614021822b0ab6129405680e3000611bc2d283ed052a1632062c2fb062e0c6403a8961108a2592037c02100c100de0108e16805f2b14022880c80430dbc062802100be00dc2a190251e8a08bc13b806f005e30d2010c0c5052e017c01b802106de3c7436c86e51f0231ec67685eb070e339a062c05f006e054c0a6807100420dbc11d80c50c46) (ReplayFast.packedGroup 6 0x2c01f800100e205340a9801b004e003c3228011003a12fc4c5898f080240946604011801a009c15c805900ba37a44db8233003e26f2007c32f02a60534038818f007e03e406c805503ce03ec04a80cd04960272005c0070b4600e4000807101de006a003c04f007e000c10880010216054c02d85732192288c1918523002a006c109870c80070444000c02b0002263c0038059001604bc001894f002e18a400889c9108e0c141df89df1b1224643a6400180b2005c3148003001e00ac10a80070046000449f850d077e25244b980c1012e017c12f4001822a0084015800b0002004c2b84001801a005c010842d00560004003836f001e016400e850d0616006c01280270c7e025c86380130a5e26ec00889c70d0a09646658cc3082e31ca012c40f00d1008e00b8021085a000c0ea801301f9008600b8003001e00ac10a8001000e0dbc02c802103aa06a40e9801d0a1a006c11a8023004a00348418027081e43942a68c8703260abc0d080d11a4a08f423e80f506b604e2012c0590a1a00041858d088047008400181d5002e003c17d831d065600340308423006e025c01390c70439008600b800f00560854000800700b20084014820480430164286814e802f0084001800b12aa074c00889cf064a005c0ae803b0331004600883ca8043002c0018955000e003c18e800d065601841c58037009a0adc86389c2802f002c0018955005627f400782150002001c01080170046009a00bc00b00b200ac4fe8631000625540078215000e025c6c58a5513860ad408f802500be005c730888b070e41e2012c10f00b20e341df834d13ca02f40298b6a80470034087840f057a03844ca805f00460182010c059021e18c48418027081e3ee4392872b0df619ac1df89e5017a1cc45b58e2d0efe015c031813d023a0142001c00b004200ac087800313290086015802d00560004005800f00b2000c4c78585004a016470887270cf6261401080270af60034018898d005238d44c4402188b20084006823d130500b602c817704a606a2015c3cf000f00ac003800b015500ae05f804e8047011c3ad400b8afe1914000800b0056201419080d30316263c2b981210b9e00741688feb004500ae322800b02ee253c015898e80171914000852b0c8a00040078059005a0c8406985730b9e002c013840f006602cc0fb83bf075e0a4c4c4809f1eca06a2019c007130d00b62b986450016009c007804d081e00b401986450002103c1018067036100ce0078027081e013414b402d86560a5a007c169005a00cc01a802d000223940078115100a0c84069818b05a2173c6af80239fc2008a007c00f022a0032007c05911ca23f42868035001e00b447b806502d23eac1f28113077e3f8487288f0806b00b447b816900b200d4841800d11ca15cc47e8fab00260f9201ac169005a00ce46d800311c900b647283cf000d000e01d802d000600ac003836f0142007400081c50036018411a82b5065611540e78045012e1e740848059006a12a46e180b10d3a35144f286ed0e76091426784cb1af9000e001802d877e001a001c05f000e0dbc050801d0002071402c8003070e00cc70d850d090200b460f4033806600ac4fe400380b200cc02f802b014207140be8011007a3cb405a808b00862984541832502be02f4001811b037e076410540438142035c3368755003a05f45c2801b0a3a020201ac04313f900ce02f802b000e02840e280d7016219ac3958033010e023485b802713ee100420789ef11fa43841af807302e500ce00385a3012e00cc00d8071059e03ba019c00700be028406b866b0e5602c4015838700b241f4853888a805700cc1958035000215cc29580a9012e39240158026806b00cc23c817d003a00f400d820f010100ce0be8033006a012406587808093026c030403582fa00cc105814a8067025c00380a1000200d401983090e720032019c13b003a1154084836f18aa006c11a8049039e00cc0174049870e012c0248c48806b0004437875b00d6018400d83310ae609047f0857f006901ae0be857f05c901a6683831d065604040064065839a072c0b44055844a3b1a027c007130e0066322800a801f001c472400b804e0154005804f06de001c047893f003213fc14f800f01fe241a027c36f2156009c027800b1c2e019402a80070afe24fc2c28c1480cb002c1b78007042d002e02a802706de001c0058059127e263c00c829e801f023c49f8019053e0742005c3bb056a076402a802706de427c00a800b0402003c041815d036a039417d8111001a075c15c809104c60d844a1405582160dbc70b8027009e42ac00380af042e3042012c433004901460e6805101ce049a021c177014212041df89de800f001c00d402d855e318a015c04106ae10c2003c02d0056013c02182110b4642ac1958007008208bc24240438c8a0784034806102d600b4015804f0082168c8558a3501e23afa015c02b014e15fc01580a70c8a275c0c880590086201406189471c5e09d40528f86808700340c8802b014e19144eb81cd0fde01f431c8059005a08d402082b50656010c83e81410e52014402a8673034a02dc05c8033014626d4162814711dd010e322802d0b4642ac020801d1f6240540ff8fd3008500ae01685a300ca00ac035807500da0cac020810b0186037c01d8c5480eb)) (q (ReplayFast.packedGroup 2 0x13c1e7800d00320b1409d801b046a4124085838d077e0d3469d8007039e04240178454800f000409d8059131e06a4812893f1312071c003807b0e39001e0038c6f04f631f2003c00700020b142b18d38800f0184001c00302ae0002001c003000e00040a98dd10011001e001800d000e017c037827906de) (ReplayFast.packedGroup 0 0x20800300c200ec00280030656000416782cb1e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23869 : (runProg 6 (evenMask 217) (s23869,get4 s23869 0) p23869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u122 (R u106 (R u74 Z2172 74) 106) 122)
  have u110 := (R u122 (R u106 (R u74 Z2181 74) 106) 122)
  have u98 := (R u122 (R u106 (R u74 Z2182 74) 106) 122)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4240 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z5311 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2248,(R Z6839 u98 98),Z2248,Z2248⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z193 u84 84),Z4692,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u74 Z1317 74),Z5833,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u113 Z2533 113),Z7351,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨(R u74 Z488 74),(R Z4944 u86 86),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1507,(R Z6255 u98 98),Z1507,Z1507⟩,⟨(R u113 Z2744 113),Z7702,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩,⟨⟨(R Z692 u10 10),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1834,(R (R Z6556 u98 98) u110 110),Z1834,Z1834⟩,(R u122 (R u106 Z3011 106) 122),(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4298 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z5411 u86 86),Z1075,Z1075⟩,⟨Z2319,Z6934,Z2319,Z2319⟩,(R u127 Z3260 127)⟩,⟨⟨Z261,Z4737,Z261,Z261⟩,⟨Z1371,Z5968,Z1371,Z1371⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7441,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3517⟩,⟨⟨(R u15 Z519 15),Z5017,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1542 96),Z6320,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u63 Z2814 63),(R (R Z7787 u108 108) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3749⟩,⟨⟨(R u15 Z731 15),(R (R Z5222 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z6611 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3068,(R (R Z4056 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4438,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 Z1158 88),Z5562,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6978 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z328 79),(R Z4789 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1418 u20 20),(R Z6016 u110 110),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2636 113),(R (R Z7592 u98 98) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨Z582,(R (R Z5059 u20 20) u84 84),Z582,Z582⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2885 u24 24) u40 40),Z3799⟩,⟨⟨Z758,(R (R Z5245 u20 20) u84 84),Z758,Z758⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6680 u108 108),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3115,Z4118⟩⟩,⟨⟨⟨Z150,Z4568,Z150,Z150⟩,⟨Z1242,Z5704,Z1242,Z1242⟩,⟨(R u49 Z2509 49),Z7006,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378⟩,⟨⟨(R u104 Z383 104),Z4917,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1480,Z6071,Z1480,Z1480⟩,⟨(R Z2695 u84 84),(R Z7650 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3639⟩,⟨⟨(R u15 Z622 15),Z5110,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z6511 u105 105),Z1808,Z1808⟩,(R u122 (R u113 Z2943 113) 122),Z3863⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5289 u20 20) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2107 u42 42),(R Z6788 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3177,(R (R (R Z4192 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4247 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R Z5330 u86 86),Z1023,Z1023⟩,⟨Z2252,(R Z6846 u98 98),Z2252,Z2252⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z213 1),Z4706,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u74 Z1326 74),Z5858,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u113 Z2537 113),Z7412,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R u74 Z496 74),(R Z4949 u86 86),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1517,Z6264,Z1517,Z1517⟩,⟨Z2757,(R Z7728 u110 110),Z2757,Z2757⟩,Z3701⟩,⟨⟨(R Z697 u10 10),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1854,(R Z6564 u98 98),Z1854,Z1854⟩,(R u63 Z3025 63),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,Z5423,Z1084,Z1084⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6941 u108 108),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u102 Z277 102),Z4758,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1382,Z5980,Z1382,Z1382⟩,⟨(R u49 Z2598 49),Z7459,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R u79 Z543 79),Z5035,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6340,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),(R Z7813 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨(R u15 Z741 15),(R (R Z5229 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6620,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3091,Z4068⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z5576,Z1171,Z1171⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6983,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3319⟩,⟨⟨(R u79 Z340 79),Z4816,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1430,Z6024,Z1430,Z1430⟩,⟨Z2664,(R Z7625 u108 108),Z2664,Z2664⟩,Z3591⟩,⟨⟨Z590,(R (R Z5065 u20 20) u84 84),Z590,Z590⟩,⟨(R Z1736 u42 42),Z6460,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u104 (R u88 Z2895 88) 104),Z3823⟩,⟨⟨(R u15 Z763 15),(R (R Z5254 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2062 104),(R Z6696 u110 110),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u63 Z3128 63),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4626,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1268,Z5775,Z1268,Z1268⟩,⟨(R u49 Z2515 49),(R Z7032 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3394⟩,⟨⟨(R u104 Z392 104),(R (R Z4923 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1490,(R Z6083 u108 108),Z1490,Z1490⟩,⟨(R Z2699 u84 84),Z7665,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3645⟩,⟨⟨(R u79 Z645 79),Z5151,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R Z6520 u110 110),Z1814,Z1814⟩,(R u122 Z2992 122),Z3873⟩,⟨⟨(R u18 Z882 18),(R (R Z5299 u20 20) u84 84),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2192,(R Z6819 u98 98),Z2192,Z2192⟩,(R Z3200 u58 58),(R (R Z4202 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4258 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u17 17),(R Z5378 u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2262,(R Z6875 u108 108),Z2262,Z2262⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z227 65),Z4714,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5864,Z1343,Z1343⟩,⟨(R u49 Z2542 49),Z7426,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4971,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R Z1524 u32 32),(R Z6280 u110 110),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R Z2778 u38 38),(R Z7738 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3719⟩,⟨⟨(R u74 Z708 74),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1892 u38 38),(R Z6580 u105 105),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3049 127),Z4018⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4390,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1095 18),Z5529,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2358,(R Z6966 u108 108),Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨(R u102 Z288 102),(R (R Z4772 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1392 u95 95),Z5995,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2621 113),Z7486,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3553⟩,⟨⟨(R u79 Z551 79),Z5046,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6411 u98 98),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u127 Z2852 127),Z3764⟩,⟨⟨(R u79 Z746 79),(R (R Z5233 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R (R Z6656 u105 105) u108 108),Z1977,Z1977⟩,Z3096,Z4090⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4494,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5585,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2454,(R Z6988 u110 110),Z2454,Z2454⟩,Z3326⟩,⟨⟨(R u79 Z346 79),Z4822,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1444 u84 84),Z6044,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2672 u20 20),Z7640,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3596⟩,⟨⟨Z599,(R (R Z5070 u20 20) u84 84),Z599,Z599⟩,⟨Z1786,(R Z6476 u108 108),Z1786,Z1786⟩,(R u104 (R u88 Z2901 88) 104),Z3829⟩,⟨⟨(R u79 Z786 79),(R (R Z5269 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6720,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u127 Z3153 127),Z4170⟩⟩,⟨⟨⟨Z176,Z4638,Z176,Z176⟩,⟨Z1285,Z5781,Z1285,Z1285⟩,⟨(R u113 Z2525 113),(R Z7327 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨Z406,(R (R Z4929 u20 20) u84 84),Z406,Z406⟩,⟨(R Z1494 u95 95),Z6091,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2719 49),(R Z7680 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨(R u79 Z656 79),Z5155,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,(R Z6536 u98 98),Z1820,Z1820⟩,(R u122 Z3002 122),Z3878⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z5303 u20 20) u84 84),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2212,(R Z6825 u110 110),Z2212,Z2212⟩,(R u122 Z3210 122),(R (R Z4216 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4282 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R Z5404 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z6917,Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z238 65),Z4726,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z5872,Z1366,Z1366⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7431,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3498⟩,⟨⟨(R u74 Z506 74),Z4977,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1530 96),Z6304,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u102 Z2796 102),(R (R Z7761 u98 98) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3729⟩,⟨⟨(R Z721 u110 110),(R (R Z5209 u20 20) u84 84),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1897,Z6591,Z1897,Z1897⟩,(R u127 Z3057 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4408,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),Z5547,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2371 u42 42),Z6973,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4780 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1398,(R Z6007 u105 105),Z1398,Z1398⟩,⟨(R u113 Z2632 113),(R Z7578 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨Z562,Z5052,Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6432 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2870,Z3774⟩,⟨⟨(R u79 Z751 79),(R (R Z5241 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),(R Z6667 u105 105),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3106,Z4104⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4508,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,Z5641,Z1236,Z1236⟩,⟨Z2477,(R (R Z6996 u98 98) u108 108),Z2477,Z2477⟩,Z3352⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4894,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1470,(R Z6063 u98 98),Z1470,Z1470⟩,⟨Z2684,(R (R Z7646 u98 98) u105 105),Z2684,Z2684⟩,Z3632⟩,⟨⟨Z608,(R Z5083 u86 86),Z608,Z608⟩,⟨Z1791,(R Z6495 u98 98),Z1791,Z1791⟩,Z2912,Z3854⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5274 u20 20) u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6729,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3164 127),Z4178⟩⟩,⟨⟨⟨Z189,Z4678,Z189,Z189⟩,⟨(R u18 Z1290 18),Z5788,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u113 Z2529 113),(R Z7338 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4934 u20 20) u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1499 u95 95),Z6236,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2733 113),(R (R Z7692 u98 98) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩,⟨⟨(R u79 Z660 79),Z5185,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R (R Z6548 u98 98) u105 105),Z1827,Z1827⟩,(R u122 Z3006 122),Z3883⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5307 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2237 u105 105) u108 108),Z6830,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3218,(R (R Z4234 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4242 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R (R Z5312 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2249,(R (R Z6843 u98 98) u108 108),Z2249,Z2249⟩,(R u63 Z3235 63)⟩,⟨⟨Z194,Z4694,Z194,Z194⟩,⟨(R u122 Z1318 122),Z5834,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u113 Z2534 113),(R (R Z7357 u98 98) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4946 u86 86),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1508,(R Z6256 u98 98),Z1508,Z1508⟩,⟨(R u113 Z2745 113),(R (R Z7723 u108 108) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3688⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1838,(R Z6559 u98 98),Z1838,Z1838⟩,(R u122 Z3013 122),Z3978⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4300 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1081 18),(R Z5413 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2341,Z6935,Z2341,Z2341⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z270 u38 38),Z4750,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1375,Z5971,Z1375,Z1375⟩,⟨Z2594,Z7442,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u15 Z524 15),Z5019,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1551 u86 86),(R Z6328 u105 105),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u63 Z2815 63),(R Z7788 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨(R u15 Z732 15),(R (R Z5223 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z6612 u108 108),Z1912,Z1912⟩,Z3071,(R Z4058 u86 86)⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨(R u88 Z1159 88),Z5563,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6979,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z331 79),(R Z4795 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 Z1421 96),Z6019,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2645,(R Z7595 u98 98),Z2645,Z2645⟩,Z3581⟩,⟨⟨Z585,(R (R Z5060 u20 20) u84 84),Z585,Z585⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6453 u98 98),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2886,Z3810⟩,⟨⟨(R u15 Z759 15),(R (R Z5246 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6683 u108 108),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R Z3122 u108 108),Z4120⟩⟩,⟨⟨⟨Z152,Z4576,Z152,Z152⟩,⟨(R Z1259 u17 17),Z5707,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u49 Z2510 49),Z7007,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4920,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1481,Z6072,Z1481,Z1481⟩,⟨(R Z2696 u84 84),(R Z7655 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3641⟩,⟨⟨(R u15 Z630 15),Z5112,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1809,(R Z6512 u105 105),Z1809,Z1809⟩,(R u122 (R u113 Z2947 113) 122),Z3864⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5290 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),Z6791,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3197,(R (R Z4194 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4248 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R Z5339 u86 86),Z1025,Z1025⟩,⟨Z2259,(R Z6851 u108 108),Z2259,Z2259⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z221 65),Z4708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u122 (R u74 Z1330 74) 122),Z5859,(R u122 (R u74 Z1330 74) 122),(R u122 (R u74 Z1330 74) 122)⟩,⟨(R u113 Z2538 113),(R Z7418 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4950 u86 86),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1518,(R Z6272 u105 105),Z1518,Z1518⟩,⟨Z2766,Z7730,Z2766,Z2766⟩,Z3703⟩,⟨⟨(R u74 Z702 74),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u104 Z1863 104),Z6571,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u63 Z3037 63),Z3994⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4356,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,Z5515,Z1086,Z1086⟩,⟨(R Z2345 u110 110),(R Z6942 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1388 u95 95),Z5984,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2608 49),(R Z7480 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3540⟩,⟨⟨(R u79 Z544 79),Z5042,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6344,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u127 Z2847 127),(R (R Z7835 u105 105) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩,⟨⟨(R u79 Z742 79),(R (R Z5230 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),Z6623,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3092 u58 58),Z4072⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4468,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z5578,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6984,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z341 79),Z4818,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1432 96),Z6039,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2668,Z7630,Z2668,Z2668⟩,Z3593⟩,⟨⟨(R Z591 u10 10),(R (R Z5067 u20 20) u84 84),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6463,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u104 Z2897 104),Z3826⟩,⟨⟨(R u15 Z765 15),(R (R Z5255 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2063 104),Z6703,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z3140 63),Z4134⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4628,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1273,Z5777,Z1273,Z1273⟩,⟨(R u49 Z2516 49),Z7034,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3395⟩,⟨⟨(R u88 Z393 88),(R (R Z4924 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,(R Z6084 u108 108),Z1491,Z1491⟩,⟨Z2700,(R (R Z7673 u105 105) u108 108),Z2700,Z2700⟩,Z3647⟩,⟨⟨(R u79 Z646 79),Z5152,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,Z6524,Z1815,Z1815⟩,(R u122 (R u106 Z2994 106) 122),Z3874⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z5300 u20 20) u84 84),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z2193,Z6821,Z2193,Z2193⟩,Z3201,(R (R Z4206 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4266 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R Z5380 u86 86),Z1063,Z1063⟩,⟨(R Z2263 u42 42),(R Z6876 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z232 65),Z4716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,Z5868,Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R Z7428 u105 105),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3493⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4973,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R Z1526 u32 32),Z6284,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2781,(R (R Z7743 u98 98) u108 108),Z2781,Z2781⟩,Z3721⟩,⟨⟨(R u74 Z709 74),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1893 u38 38),(R Z6583 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3050 127),Z4026⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4400,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1096,Z5531,Z1096,Z1096⟩,⟨Z2364,Z6968,Z2364,Z2364⟩,(R u127 Z3291 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z4774 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1393 u95 95),Z5996,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2622 113),(R Z7568 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3563⟩,⟨⟨(R u79 Z555 79),Z5047,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6412 u98 98),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,Z2855,Z3765⟩,⟨⟨(R u79 Z747 79),(R (R Z5234 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),(R (R Z6660 u105 105) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3097 u58 58),Z4092⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5611,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2466,Z6989,Z2466,Z2466⟩,Z3327⟩,⟨⟨Z349,Z4823,Z349,Z349⟩,⟨Z1447,Z6051,Z1447,Z1447⟩,⟨(R Z2673 u20 20),Z7641,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3602⟩,⟨⟨(R u74 Z602 74),(R (R Z5071 u20 20) u84 84),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1787,(R Z6480 u110 110),Z1787,Z1787⟩,(R u88 Z2903 88),Z3830⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5271 u20 20) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6721 u98 98),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u127 Z3154 127),Z4172⟩⟩,⟨⟨⟨Z182,Z4642,Z182,Z182⟩,⟨Z1286,Z5782,Z1286,Z1286⟩,⟨(R u113 Z2526 113),Z7330,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),(R (R Z4931 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u95 95),Z6092,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2727 113),(R Z7683 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3663⟩,⟨⟨(R u79 Z657 79),Z5156,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R Z6539 u98 98),Z1821,Z1821⟩,(R u122 (R u106 Z3003 106) 122),Z3879⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z5304 u20 20) u84 84),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2214,Z6826,Z2214,Z2214⟩,Z3212,(R (R Z4222 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4290 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),(R Z5406 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2300,Z6921,Z2300,Z2300⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z239 65),Z4728,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1367,Z5942,Z1367,Z1367⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7432,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3500⟩,⟨⟨Z512,Z4978,Z512,Z512⟩,⟨Z1536,(R Z6311 u98 98),Z1536,Z1536⟩,⟨(R Z2801 u86 86),(R (R Z7763 u98 98) u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3733⟩,⟨⟨(R u15 Z726 15),(R (R Z5212 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1899 102),Z6592,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3061 127),Z4046⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4418,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1153 u24 24),Z5550,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2372 u38 38),Z6974,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4781 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R Z6008 u105 105),Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R Z7583 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3574⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6436 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2882 u24 24) u40 40),Z3793⟩,⟨⟨(R u79 Z753 79),(R (R Z5242 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2010 104),(R Z6668 u105 105),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u122 Z3108 122),Z4106⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,Z5643,Z1238,Z1238⟩,⟨(R Z2478 u40 40),(R Z6998 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3355⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4904 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1471,(R Z6064 u98 98),Z1471,Z1471⟩,⟨Z2687,(R (R Z7647 u98 98) u108 108),Z2687,Z2687⟩,Z3633⟩,⟨⟨(R Z616 u108 108),(R Z5084 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1796,(R Z6496 u98 98),Z1796,Z1796⟩,(R u49 Z2927 49),Z3855⟩,⟨⟨(R u79 Z791 79),(R (R Z5275 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2081 104),Z6777,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u127 Z3165 127),Z4182⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4680,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u18 Z1293 18),Z5823,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u113 Z2530 113),Z7341,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R (R Z4935 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z6244,Z1500,Z1500⟩,⟨(R u113 Z2738 113),(R Z7694 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩,⟨⟨Z669,Z5188,Z669,Z669⟩,⟨Z1828,(R (R Z6551 u98 98) u108 108),Z1828,Z1828⟩,(R u122 (R u106 Z3007 106) 122),Z3884⟩,⟨⟨Z960,(R (R Z5308 u20 20) u84 84),Z960,Z960⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6834 u108 108),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,(R u122 Z3221 122),(R (R Z4236 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4244 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5317 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2250,(R (R Z6844 u98 98) u110 110),Z2250,Z2250⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u74 Z1320 74),Z5853,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u113 Z2535 113),(R (R Z7388 u108 108) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3462⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4947 u86 86),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1509,Z6260,Z1509,Z1509⟩,⟨Z2750,(R Z7724 u108 108),Z2750,Z2750⟩,Z3697⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u104 Z1850 104),(R Z6560 u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3018,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4302 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1082 18),(R Z5414 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6936 u98 98),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3264⟩,⟨⟨(R Z272 u38 38),(R (R Z4751 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1376,Z5972,Z1376,Z1376⟩,⟨(R u49 Z2596 49),(R (R Z7448 u98 98) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),Z5020,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7789 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩,⟨⟨(R u15 Z735 15),(R (R Z5225 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z6615 u110 110),Z1923,Z1923⟩,Z3079,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z5565,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6980,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z334 79),Z4799,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1426 96),Z6020,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2647,Z7603,Z2647,Z2647⟩,Z3582⟩,⟨⟨(R Z587 u10 10),(R (R Z5061 u20 20) u84 84),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6456 u98 98),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u88 Z2889 88),Z3813⟩,⟨⟨(R u15 Z760 15),(R (R Z5248 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6684 u108 108),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z3124,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,Z4584,Z159,Z159⟩,⟨(R Z1260 u17 17),Z5764,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u49 Z2511 49),(R Z7028 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨Z390,(R (R (R Z4921 u20 20) u84 84) u86 86),Z390,Z390⟩,⟨Z1482,(R Z6079 u105 105),Z1482,Z1482⟩,⟨(R Z2697 u84 84),Z7657,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3642⟩,⟨⟨(R u15 Z632 15),Z5114,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1812,(R Z6516 u108 108),Z1812,Z1812⟩,(R u113 Z2953 113),Z3866⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5291 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,(R Z6813 u108 108),Z2189,Z2189⟩,(R Z3198 u58 58),(R (R Z4198 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4250 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u17 17),(R Z5374 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2260,(R Z6852 u110 110),Z2260,Z2260⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z225 65),Z4710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u122 (R u74 Z1333 74) 122),Z5862,(R u122 (R u74 Z1333 74) 122),(R u122 (R u74 Z1333 74) 122)⟩,⟨(R u113 Z2540 113),Z7423,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u74 Z499 74),Z4956,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1519,(R Z6275 u108 108),Z1519,Z1519⟩,⟨Z2768,(R (R Z7736 u98 98) u108 108),Z2768,Z2768⟩,Z3706⟩,⟨⟨(R u74 Z703 74),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6572,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3042,Z3998⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1093 18),Z5524,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2351,Z6943,Z2351,Z2351⟩,(R u63 Z3269 63)⟩,⟨⟨Z284,(R (R Z4770 u20 20) u84 84),Z284,Z284⟩,⟨(R Z1389 u95 95),(R Z5991 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2609 49),(R Z7481 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3542⟩,⟨⟨(R u79 Z545 79),Z5043,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6404,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u127 Z2849 127),(R (R Z7843 u108 108) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩,⟨⟨(R u79 Z743 79),(R (R Z5231 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6624,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R Z3094 u58 58),Z4076⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4482,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u95 95),Z5580,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6986 u105 105),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3323⟩,⟨⟨(R u79 Z343 79),Z4820,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 Z1433 96),Z6040,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2670 u20 20),(R Z7633 u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3594⟩,⟨⟨(R u74 Z593 74),(R (R Z5068 u20 20) u84 84),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1765,Z6464,Z1765,Z1765⟩,(R u88 Z2898 88),Z3827⟩,⟨⟨(R u15 Z767 15),(R (R Z5256 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2064 104),Z6704,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3151 127),Z4142⟩⟩,⟨⟨⟨Z172,Z4634,Z172,Z172⟩,⟨Z1282,Z5778,Z1282,Z1282⟩,⟨(R u49 Z2518 49),Z7305,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4925 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1492,(R Z6087 u110 110),Z1492,Z1492⟩,⟨(R u49 Z2706 49),(R Z7676 u105 105),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u79 Z647 79),Z5153,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z6527,Z1817,Z1817⟩,(R u122 Z2995 122),Z3875⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z5301 u20 20) u84 84),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2197,(R Z6823 u105 105),Z2197,Z2197⟩,(R Z3203 u58 58),(R (R Z4214 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4274 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R Z5381 u86 86),Z1065,Z1065⟩,⟨(R Z2264 u42 42),(R Z6878 u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z233 65),Z4718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,Z5870,Z1357,Z1357⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7429 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3495⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4974,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u96 Z1527 96),Z6288,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u102 Z2787 102),(R (R (R Z7759 u98 98) u108 108) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3725⟩,⟨⟨Z711,(R (R (R Z5207 u20 20) u84 84) u86 86),Z711,Z711⟩,⟨(R Z1894 u38 38),(R Z6584 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3051 127),Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5545,Z1129,Z1129⟩,⟨(R (R Z2369 u38 38) u42 42),Z6971,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z4776 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1394,Z5999,Z1394,Z1394⟩,⟨(R u113 Z2623 113),(R Z7573 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3564⟩,⟨⟨(R u79 Z556 79),Z5049,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6416,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,Z2859,Z3771⟩,⟨⟨(R u79 Z748 79),(R (R Z5237 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2002 u40 40),(R Z6663 u105 105),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u122 Z3099 122),Z4098⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5613,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2467,Z6990,Z2467,Z2467⟩,Z3328⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨Z1468,Z6052,Z1468,Z1468⟩,⟨Z2678,(R Z7643 u98 98),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R u74 Z603 74),(R (R Z5072 u20 20) u84 84),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1788,Z6484,Z1788,Z1788⟩,(R u104 (R u88 Z2904 88) 104),Z3831⟩,⟨⟨(R u79 Z788 79),(R (R Z5272 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6726 u108 108),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u127 Z3162 127),Z4174⟩⟩,⟨⟨⟨Z185,Z4644,Z185,Z185⟩,⟨Z1287,Z5784,Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R Z7333 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4932 u20 20) u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1496 u95 95),Z6095,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2731 113),Z7685,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩,⟨⟨(R u79 Z658 79),Z5179,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z6540 u98 98),Z1822,Z1822⟩,(R u122 Z3004 122),Z3880⟩,⟨⟨Z917,(R (R Z5305 u20 20) u84 84),Z917,Z917⟩,⟨Z2235,Z6827,Z2235,Z2235⟩,(R u122 Z3214 122),(R (R Z4224 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4292 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),(R Z5407 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2301,(R Z6927 u108 108),Z2301,Z2301⟩,(R u127 Z3257 127)⟩,⟨⟨Z244,Z4730,Z244,Z244⟩,⟨Z1369,Z5955,Z1369,Z1369⟩,⟨(R u113 Z2568 113),(R Z7434 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3505⟩,⟨⟨(R u15 Z513 15),Z5015,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1538 96),(R Z6312 u98 98),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2806,(R (R Z7764 u98 98) u110 110),Z2806,Z2806⟩,Z3735⟩,⟨⟨(R u15 Z728 15),(R (R Z5219 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1901 102),Z6596,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3062 127),Z4050⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4419,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1154 u24 24),Z5560,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6976 u105 105),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4782 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1410,(R Z6011 u108 108),Z1410,Z1410⟩,⟨(R u113 Z2634 113),(R Z7584 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨Z573,Z5055,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2883 u24 24) u40 40),Z3794⟩,⟨⟨(R u79 Z755 79),(R (R Z5243 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,(R (R Z6676 u108 108) u110 110),Z2029,Z2029⟩,(R u122 Z3110 122),Z4108⟩⟩,⟨⟨⟨Z139,Z4512,Z139,Z139⟩,⟨Z1239,Z5648,Z1239,Z1239⟩,⟨(R Z2479 u40 40),(R Z6999 u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3357⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4915,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1478,Z6067,Z1478,Z1478⟩,⟨Z2690,(R (R Z7648 u98 98) u110 110),Z2690,Z2690⟩,Z3635⟩,⟨⟨Z618,(R Z5087 u86 86),Z618,Z618⟩,⟨Z1799,Z6500,Z1799,Z1799⟩,(R u49 Z2932 49),Z3860⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5276 u20 20) u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2104 u42 42),Z6781,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3166 127),Z4188⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4682,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u18 Z1299 18),Z5824,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u113 Z2531 113),(R Z7343 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3455⟩,⟨⟨(R u65 Z449 65),(R (R Z4936 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,Z6248,Z1505,Z1505⟩,⟨(R u113 Z2739 113),(R Z7695 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨Z1832,(R (R Z6552 u98 98) u108 108),Z1832,Z1832⟩,(R u122 (R u106 Z3008 106) 122),Z3885⟩,⟨⟨Z961,(R (R Z5309 u20 20) u84 84),Z961,Z961⟩,⟨(R Z2240 u108 108),Z6836,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3227 u110 110),(R (R Z4238 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4246 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z5328 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2251,(R Z6845 u98 98),Z2251,Z2251⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z201 1),Z4704,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u122 (R u74 Z1324 74) 122),Z5855,(R u122 (R u74 Z1324 74) 122),(R u122 (R u74 Z1324 74) 122)⟩,⟨(R u113 Z2536 113),(R Z7390 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4948 u86 86),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1510,Z6263,Z1510,Z1510⟩,⟨Z2753,(R Z7725 u108 108),Z2753,Z2753⟩,Z3699⟩,⟨⟨Z695,(R (R (R Z5198 u20 20) u84 84) u86 86),Z695,Z695⟩,⟨(R u104 Z1851 104),(R Z6563 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u63 Z3024 63),(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4310 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1083 18),(R Z5417 u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2343 u105 105) u110 110),Z6937,(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,(R u63 Z3265 63)⟩,⟨⟨Z275,Z4754,Z275,Z275⟩,⟨Z1381,Z5979,Z1381,Z1381⟩,⟨(R u49 Z2597 49),(R Z7451 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨(R u79 Z539 79),Z5032,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6336 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7791 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨(R u15 Z739 15),(R (R Z5227 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6616 u110 110),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3088,Z4064⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z5573,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6982 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z335 79),Z4814,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 Z1427 96),Z6023,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2652,(R (R Z7623 u108 108) u110 110),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R Z588 u10 10),(R (R Z5063 u20 20) u84 84),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1735 u38 38),Z6459,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u88 Z2892 88),Z3817⟩,⟨⟨(R u15 Z762 15),(R (R Z5253 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2061 104),(R Z6692 u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3127 63),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4588,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1262,Z5774,Z1262,Z1262⟩,⟨(R u49 Z2514 49),(R Z7029 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3393⟩,⟨⟨(R u88 Z391 88),(R (R Z4922 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1483,(R Z6080 u105 105),Z1483,Z1483⟩,⟨(R Z2698 u84 84),Z7658,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),Z5136,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R Z6519 u110 110),Z1813,Z1813⟩,(R u113 Z2956 113),Z3868⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5298 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2191,Z6816,Z2191,Z2191⟩,(R Z3199 u58 58),(R (R Z4200 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4252 u20 20) u84 84),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1048 u17 17),(R Z5376 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2261,Z6853,Z2261,Z2261⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z226 65),Z4712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5863,Z1341,Z1341⟩,⟨Z2541,(R Z7424 u98 98),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4969,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1520,(R Z6276 u108 108),Z1520,Z1520⟩,⟨(R Z2776 u38 38),(R (R Z7737 u98 98) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3716⟩,⟨⟨Z705,(R (R (R Z5204 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨Z1871,(R Z6579 u105 105),Z1871,Z1871⟩,(R u127 Z3045 127),Z4002⟩⟩,⟨⟨⟨Z35,Z4374,Z35,Z35⟩,⟨(R u18 Z1094 18),Z5527,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2352,Z6944,Z2352,Z2352⟩,(R u63 Z3270 63)⟩,⟨⟨(R u102 Z286 102),(R (R Z4771 u20 20) u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1390 u95 95),(R Z5992 u98 98),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2610 49),(R Z7484 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩,⟨⟨(R u79 Z550 79),Z5045,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6408,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u127 Z2850 127),(R Z7846 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R (R Z5232 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z6655 u105 105) u108 108),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,(R Z3095 u58 58),Z4084⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5583,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6987 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z344 79),Z4821,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1439 96),Z6043,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2671 u20 20),(R Z7638 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3595⟩,⟨⟨(R u74 Z594 74),(R (R Z5069 u20 20) u84 84),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1770,(R Z6472 u105 105),Z1770,Z1770⟩,(R u88 Z2900 88),Z3828⟩,⟨⟨(R u79 Z785 79),(R (R Z5257 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6716,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u127 Z3152 127),Z4168⟩⟩,⟨⟨⟨Z174,Z4636,Z174,Z174⟩,⟨Z1283,Z5779,Z1283,Z1283⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7322 u98 98),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3399⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4927 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1493,(R Z6088 u110 110),Z1493,Z1493⟩,⟨(R u49 Z2707 49),(R Z7679 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨(R u79 Z648 79),Z5154,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R Z6535 u98 98),Z1818,Z1818⟩,(R u122 (R u106 Z2997 106) 122),Z3876⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z5302 u20 20) u84 84),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z2198,(R Z6824 u108 108),Z2198,Z2198⟩,(R u122 Z3208 122),(R (R Z4215 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1069,(R Z5393 u86 86),Z1069,Z1069⟩,⟨(R Z2266 u42 42),Z6881,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z237 65),Z4720,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z5871,Z1364,Z1364⟩,⟨(R u49 Z2547 49),(R Z7430 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4975,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R u96 Z1529 96),Z6300,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u102 Z2793 102),(R (R Z7760 u98 98) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3726⟩,⟨⟨(R u74 Z714 74),(R (R Z5208 u20 20) u84 84),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1896 u38 38),(R Z6588 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3056 127),Z4034⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4406,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1150 u24 24),Z5546,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6972 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z4779 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1397,Z6000,Z1397,Z1397⟩,⟨(R u113 Z2624 113),Z7576,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3566⟩,⟨⟨(R u79 Z557 79),Z5050,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6428 u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2860,Z3773⟩,⟨⟨(R u79 Z750 79),(R (R Z5239 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),(R Z6664 u105 105),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u122 Z3101 122),Z4100⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨(R Z2476 u40 40),(R Z6992 u98 98),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3351⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4879,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1469,Z6056,Z1469,Z1469⟩,⟨Z2681,(R Z7644 u98 98),Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u74 Z605 74),(R Z5074 u86 86),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1789,Z6488,Z1789,Z1789⟩,(R u104 (R u88 Z2905 88) 104),Z3832⟩,⟨⟨(R u79 Z789 79),(R (R Z5273 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6728,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u127 Z3163 127),Z4176⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4676,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1288,Z5785,Z1288,Z1288⟩,⟨(R u113 Z2528 113),Z7334,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3439⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4933 u20 20) u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1497 u95 95),Z6096,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2732 113),(R Z7688 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3666⟩,⟨⟨(R u79 Z659 79),Z5183,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R (R Z6547 u98 98) u105 105),Z1826,Z1826⟩,(R u122 (R u106 Z3005 106) 122),Z3881⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5306 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6829 u98 98),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,(R u122 Z3216 122),(R (R Z4230 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),(R Z5408 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2302,Z6930,Z2302,Z2302⟩,(R u127 Z3258 127)⟩,⟨⟨Z247,(R (R Z4734 u20 20) u84 84),Z247,Z247⟩,⟨Z1370,Z5956,Z1370,Z1370⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z7439 u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3506⟩,⟨⟨(R u15 Z518 15),Z5016,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1539 96),Z6316,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u63 Z2808 63),(R Z7766 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3746⟩,⟨⟨(R u15 Z730 15),(R (R Z5220 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R Z6607 u105 105),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3063 127),(R (R Z4054 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4420,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1156 88),Z5561,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2401,(R Z6977 u108 108),Z2401,Z2401⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4783 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z6012 u108 108),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 Z2635 113),Z7586,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3577⟩,⟨⟨Z574,(R (R (R Z5057 u20 20) u84 84) u86 86),Z574,Z574⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2884 u24 24) u40 40),Z3795⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5244 u20 20) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6679 u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u122 Z3112 122),Z4116⟩⟩,⟨⟨⟨Z141,Z4558,Z141,Z141⟩,⟨Z1241,Z5683,Z1241,Z1241⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7004 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3359⟩,⟨⟨(R u88 Z382 88),Z4916,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1479,Z6068,Z1479,Z1479⟩,⟨Z2694,(R Z7649 u98 98),Z2694,Z2694⟩,Z3637⟩,⟨⟨(R u15 Z621 15),Z5105,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,Z6504,Z1800,Z1800⟩,(R u122 (R u113 Z2940 113) 122),Z3861⟩,⟨⟨(R u79 Z793 79),(R (R Z5288 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2105 u42 42),Z6782,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3175,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4688,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1311 u10 10) u58 58),Z5828,(R (R Z1311 u10 10) u58 58),(R (R Z1311 u10 10) u58 58)⟩,⟨(R u113 Z2532 113),(R Z7348 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨(R u74 Z486 74),(R Z4942 u86 86),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1506,Z6252,Z1506,Z1506⟩,⟨(R u113 Z2743 113),(R Z7700 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨Z691,(R (R (R Z5193 u20 20) u84 84) u86 86),Z691,Z691⟩,⟨Z1833,(R (R Z6555 u98 98) u110 110),Z1833,Z1833⟩,(R u122 (R u106 Z3010 106) 122),Z3886⟩,⟨⟨Z963,(R (R Z5310 u20 20) u84 84),Z963,Z963⟩,⟨Z2247,Z6837,Z2247,Z2247⟩,(R u63 Z3233 63),(R (R Z4239 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23869 ok23869)
