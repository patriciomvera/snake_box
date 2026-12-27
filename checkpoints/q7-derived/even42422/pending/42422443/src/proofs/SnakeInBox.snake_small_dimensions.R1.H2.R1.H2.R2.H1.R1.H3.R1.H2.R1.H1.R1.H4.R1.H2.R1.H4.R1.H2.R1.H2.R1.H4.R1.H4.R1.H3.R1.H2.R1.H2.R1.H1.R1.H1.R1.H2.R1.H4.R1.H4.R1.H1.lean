import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s35553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 8559955859918876213260) (lf 57349)) (node (lf 1368227) (lf 1135020368882270286) (lf 1098987168514752560) (lf 1368227)) (node (lf 48933972369477) (lf 1116978477548601372) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 1004384090159480844) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740061028098481635332) (lf 756694357259911184) (lf 81369229459476) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 8855139796094808195088) (lf 1062968266563715152) (lf 59926403915789)) (node (lf 9224371956382669815962) (lf 9150404810258172526636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 127558314950692) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 91262686642212) (lf 9346855575561)) (node (lf 1499305) (lf 8855446040869469945872) (lf 1499305) (lf 1499305)) (node (lf 16443613413) (lf 9150593962542034059310) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 1004418178912763974) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 945847186716229670) (lf 48929945346069)) (node (lf 50033081278475) (lf 113255335444504) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 131956428636256) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408183) (lf 666607517010395144) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3309933) (lf 8560036924712169029644) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1008923975214694486) (lf 1062977062656868400) (lf 6715398561535624495238)) (node (lf 48934106488855) (lf 9297933724652820332584) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028069) (lf 1004421473555382284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033385995) (lf 1116982327450206224) (lf 6567806583544469602324) (lf 5033385995)) (node (lf 130853629149350) (lf 94567664025616) (lf 130853629149350) (lf 130853629149350)) (node (lf 1827035) (lf 8265069181109560524844) (lf 1827035) (lf 1827035)) (node (lf 2072827) (lf 1099000915765919782) (lf 2072827) (lf 2072827))) (node (node (lf 9731948680) (lf 11275624488) (lf 1062942977795899428) (lf 9731948680)) (node (lf 16845856923) (lf 819747494782369816) (lf 16845856923) (lf 16845856923)) (node (lf 16040911015) (lf 1116992771199762486) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1098989367538212938) (lf 3326229) (lf 3326229))) (node (node (lf 12550627475) (lf 1116999922186387510) (lf 1062940778772955174) (lf 12550627475)) (node (lf 15906463885) (lf 1135026961187029016) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 1135026961187029076) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 1098953083654012936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 972854491231944716) (lf 4630683653)) (node (lf 11342766217) (lf 1135030262339436640) (lf 8707908135768241799218) (lf 11342766217)) (node (lf 9076798002144061571222) (lf 119858042454056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1004410478975811604) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652990688889487364) (lf 1335320) (lf 7305712375291212873748) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 6863008529720864587792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 876611) (lf 9298167914032467279916) (lf 876611) (lf 876611)) (node (lf 115457138689183988937637950) (lf 122609640030256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 878297596391964716) (lf 1044932977064558628) (lf 14161240211)) (node (lf 1597507) (lf 94563637493784) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 1080966172667183162) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 1044957723190165586) (lf 3440927) (lf 3440927))) (node (node (lf 10537312397) (lf 1116994973108994106) (lf 801734197529428010) (lf 10537312397)) (node (lf 131405532684431) (lf 6715389547731715719196) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186161) (lf 122604673818632) (lf 70926084186161) (lf 70926084186161)) (node (lf 3457359) (lf 74772159791112) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 8560199054298754662412) (lf 10134560903)) (node (lf 129205167055019) (lf 79170474541072) (lf 9002956971651933814852) (lf 129205167055019)) (node (lf 12691900403601495457816) (lf 9298167911833444024360) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16712130777) (lf 122606955348004) (lf 16712130777) (lf 16712130777))) (node (node (lf 3154255887) (lf 878294296783290396) (lf 9002920916466635718676) (lf 3154255887)) (node (lf 169328146415636) (lf 117657408552976) (lf 169328146415636) (lf 169328146415636)) (node (lf 1597603) (lf 11677630510) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 909834883244310596) (lf 3219847) (lf 3219847))) (node (node (lf 10470203538) (lf 1008900885470511148) (lf 129749620490276) (lf 10470203538)) (node (lf 1630279) (lf 12214255640) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 138552290541646) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 630578717038575624) (lf 3375405) (lf 3375405))) (node (node (lf 1269903) (lf 16107724912) (lf 97861903990832) (lf 1269903)) (node (lf 63227757764691) (lf 9150368772665060474908) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175169768) (lf 1004410478170505224) (lf 16175169768) (lf 16175169768)) (node (lf 3359063) (lf 909801896888844296) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 765688905285795852) (lf 90119)) (node (lf 88255274378863047984037892) (lf 119859854393428) (lf 1062960569982206000) (lf 88255274378863047984037892)) (node (lf 46734814781461) (lf 8855446047466539712540) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 1004396184787566604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 92918464454789) (lf 837759150552727568) (lf 1098959680723779604) (lf 92918464454789)) (node (lf 130303739125901) (lf 6420223621556246741008) (lf 9002984000946279481426) (lf 130303739125901)) (node (lf 1794205) (lf 8264979109117012951084) (lf 1794205) (lf 1794205)) (node (lf 9298289549712696230074) (lf 134155384815652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175837705) (lf 1080953531236483100) (lf 91264834125860) (lf 26939175837705)) (node (lf 16644489384) (lf 9298239956233342550032) (lf 16644489384) (lf 16644489384)) (node (lf 1892455) (lf 9298276001523035996206) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1062958370959122502) (lf 3326221) (lf 3326221))) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 1098969576328527910) (lf 10330573011789929414664)) (node (lf 12175328513094792527882) (lf 117653516222488) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 138554572243056) (lf 16175177963) (lf 16175177963)) (node (lf 3359035) (lf 9002677715489687502856) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7231889365801174908940) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8560172053591711318066) (lf 8486322024707295297670)) (node (lf 103367511432038939215151126) (lf 8855220874082240544808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136355885498596) (lf 1098955282677751820) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10403029131) (lf 107212852920344) (lf 9002776801278559600660) (lf 10403029131)) (node (lf 26941189365801) (lf 8264916043329066860560) (lf 26941189365801) (lf 26941189365801)) (node (lf 12987084341976450662480) (lf 963864884029325356) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 2072813) (lf 1004411579963850794) (lf 2072813) (lf 2072813))) (node (node (lf 3422724115) (lf 107213658685480) (lf 108856349163556) (lf 3422724115)) (node (lf 1532061) (lf 92364614205464) (lf 1532061) (lf 1532061)) (node (lf 9076870068535266164902) (lf 8855446061760190873654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 118753631862864) (lf 3473689) (lf 3473689))) (node (node (lf 8043618171440365453450) (lf 13087752250) (lf 9002983976757023670310) (lf 8043618171440365453450)) (node (lf 1941645) (lf 1117024657037197336) (lf 1941645) (lf 1941645)) (node (lf 16175194343) (lf 1135039055815114836) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 7969741112153366380552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 801717704855011340) (lf 13221568645)) (node (lf 127554691580040) (lf 1135039058432458864) (lf 7969885260326791331908) (lf 127554691580040)) (node (lf 53332287348821) (lf 138549740404776) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 1004413777510744084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720907) (lf 117658683621400) (lf 8560090972305744085012) (lf 86321394720907)) (node (lf 3959873587) (lf 8264961079325340647440) (lf 3959873587) (lf 3959873587)) (node (lf 1990885) (lf 6863008546213539004462) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 134148203995184) (lf 2023647) (lf 2023647))) (node (node (lf 1677893651) (lf 878304193461829676) (lf 972885277557686308) (lf 1677893651)) (node (lf 680003) (lf 1116987273641295896) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 9150566947541339553850) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 1099000918718709842) (lf 3178789) (lf 3178789))) (node (node (lf 270363) (lf 13825761358) (lf 7969876238833885413418) (lf 270363)) (node (lf 1071978770998018190) (lf 7895981168451274506268) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926083956785) (lf 127558314950719) (lf 70926083956785) (lf 70926083956785)) (node (lf 3211601) (lf 1062924286098276360) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 89619861889040) (lf 1044912086343876620) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1116971880478343184) (lf 9003074065242245660740) (lf 8633913990596238000266)) (node (lf 15034163414) (lf 6715398563727063498796) (lf 15034163414) (lf 15034163414)) (node (lf 16712016089) (lf 107758515421220) (lf 16712016089) (lf 16712016089))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 1062930883168305172) (lf 5301985295)) (node (lf 30239992635415) (lf 136349106503696) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 136351119769646) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1004418178778546244) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1062968266563715108) (lf 1237015)) (node (lf 12027664488512300269574) (lf 927843783054671896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 16107044948) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 7305541231908302716936) (lf 3457327) (lf 3457327))) (node (node (lf 122056126677134) (lf 16913031292) (lf 1098976173398310960) (lf 122056126677134)) (node (lf 63228026183699) (lf 8855256896282189807644) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 74773166686216) (lf 7986896979) (lf 7986896979)) (node (lf 3211609) (lf 1098953083654373384) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 891789696731217932) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 136347495596067) (lf 129749620490288) (lf 88858040197222780681601030)) (node (lf 64327403610133) (lf 9298239962830412316700) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 882782499154460684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 92368171745412) (lf 89619862028304) (lf 7231871355800711905300) (lf 92368171745412)) (node (lf 26941189349415) (lf 8043537100045640073232) (lf 26941189349415) (lf 26941189349415)) (node (lf 2072733) (lf 11543412780) (lf 2072733) (lf 2072733)) (node (lf 1711438235534573684) (lf 1004411579695415334) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 44533509529617) (lf 1134996726765027356) (lf 1098969576328445988) (lf 44533509529617)) (node (lf 11585104751532957909034) (lf 783712100156669976) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7986798631) (lf 113261912113206) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 111057050402890) (lf 3457297) (lf 3457297))) (node (node (lf 1946378259) (lf 107214598209590) (lf 7748515307749944885286) (lf 1946378259)) (node (lf 13893197963) (lf 136347495596056) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823917) (lf 1117005965339295822) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 801715503818375176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506545) (lf 8560054939110678544396) (lf 872488965)) (node (lf 57727112241189) (lf 1080983768276009050) (lf 8560199075189475590194) (lf 57727112241189)) (node (lf 119311441748119) (lf 819747496795750440) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 747678908379611156) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 107213926793240) (lf 909808493555744788) (lf 11476885643)) (node (lf 62125695688745) (lf 6715398548333900709904) (lf 62125695688745) (lf 62125695688745)) (node (lf 106390194929471083827036192) (lf 1135001672419541036) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056863) (lf 122607492284464) (lf 1056863) (lf 1056863))) (node (node (lf 82814444134824463330082835) (lf 1080956280485314600) (lf 118753161773092) (lf 82814444134824463330082835)) (node (lf 16980074653) (lf 1080956277062172696) (lf 16980074653) (lf 16980074653)) (node (lf 13282196226605860044900) (lf 9298239977124063477814) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 129749620613200) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635348) (lf 107214866645050) (lf 882798990016774186) (lf 1279039888305635348)) (node (lf 61028331806795) (lf 6420223628153316507676) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 9150593984532266614870) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 765686706665242632) (lf 3162443) (lf 3162443)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 882782498147827724) (lf 882786900221427845)) (node (lf 58827026571307) (lf 702640708586242064) (lf 7969903274725300846660) (lf 58827026571307)) (node (lf 53332287348761) (lf 1080956277062533160) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259515496) (lf 1004421474092253204) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95117487743109) (lf 123158389325848) (lf 882786896194338836) (lf 95117487743109)) (node (lf 1089973376620322978) (lf 102264245534736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990887) (lf 8855256906177794457646) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 97862910869554) (lf 8658067569) (lf 8658067569))) (node (node (lf 46731190542357) (lf 13087637548) (lf 108857020432420) (lf 46731190542357)) (node (lf 1728707) (lf 11677319192) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465768) (lf 9150666026733141884986) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326245) (lf 1098997064119607384) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 14362001443) (lf 972870983906623530) (lf 221207)) (node (lf 62127843434513) (lf 9297933718055750565916) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991998988336) (lf 74773166325768) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342673) (lf 7969795155348894924808) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 102265520676922) (lf 9002983962463372509196) (lf 1122313)) (node (lf 26941055131661) (lf 6420169578360718196752) (lf 9002956972751445442630) (lf 26941055131661)) (node (lf 16644833497) (lf 8264925065921484406828) (lf 16644833497) (lf 16644833497)) (node (lf 8389615723) (lf 111057050353700) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892722831) (lf 878304192388087836) (lf 9002956945263654748180) (lf 13892722831)) (node (lf 11437512784544503578646) (lf 9150512881256066826256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693637) (lf 8265069182209072152622) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1062957271447494724) (lf 3211529) (lf 3211529))) (node (node (lf 3691175943) (lf 878301994572759086) (lf 1099008059235991588) (lf 3691175943)) (node (lf 118211393151111) (lf 13825064984) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 123159664394326) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 8559919828922833928200) (lf 3211569) (lf 3211569))) (node (node (lf 2214797329) (lf 963883583041880142) (lf 1044942872669356080) (lf 2214797329)) (node (lf 133605361377491) (lf 10469670940) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1044909887320743944) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 8707908112678497615880) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1062926485121433612) (lf 1597573)) (node (lf 100617059377319) (lf 138549404860500) (lf 1098993765584617520) (lf 100617059377319)) (node (lf 1761367) (lf 774711500521963560) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 909804096918732812) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812045835) (lf 981874338628845584) (lf 8560036929110215540756) (lf 1812045835)) (node (lf 131403384971431) (lf 9297915697060171284496) (lf 131403384971431) (lf 131403384971431)) (node (lf 778331) (lf 131952938975276) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 1004418176765280294) (lf 16980599029) (lf 16980599029))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 891806189405683748) (lf 79724190736521)) (node (lf 12550824091) (lf 1080949679992307736) (lf 12550824091) (lf 12550824091)) (node (lf 16577798375) (lf 136351656640566) (lf 16577798375) (lf 16577798375)) (node (lf 3424531) (lf 1004421477716131914) (lf 3424531) (lf 3424531))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 9002893904764476096550) (lf 6107389979)) (node (lf 15906463941) (lf 1117010363385823256) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 1008923970718318676) (lf 15906676909) (lf 15906676909)) (node (lf 3178821) (lf 74772159692808) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 882782497342357516) (lf 1409392645)) (node (lf 26940786647049) (lf 1080987066810892384) (lf 1062947375842721842) (lf 26940786647049)) (node (lf 135804116164807) (lf 8264979106917989695528) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 122605479002132) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 107214597963800) (lf 1044916484390125588) (lf 15944059559947)) (node (lf 62125695672337) (lf 8264925050528321617936) (lf 62125695672337) (lf 62125695672337)) (node (lf 876647) (lf 8855419034664868462636) (lf 876647) (lf 876647)) (node (lf 974959) (lf 122608834625584) (lf 974959) (lf 974959))) (node (node (lf 14161191059) (lf 1116999921246863400) (lf 882803388063301668) (lf 14161191059)) (node (lf 138550948757660) (lf 819749693805658136) (lf 138550948757660) (lf 138550948757660)) (node (lf 13282196226605860044840) (lf 131953878499386) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490077) (lf 134155384815696) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 981891933633462330) (lf 972870983906361386) (lf 86322065875085)) (node (lf 100949364644900102929465358) (lf 7895963154052764991516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 9150666047623862812768) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 801715503818473480) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 8560181039900245147660) (lf 2617434119)) (node (lf 90068884532267570048622626) (lf 819734300642705424) (lf 1062957271447371844) (lf 90068884532267570048622626)) (node (lf 66526426865689) (lf 8855401018067335692328) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872528070710125199448) (lf 1062972117538930708) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 11610988677) (lf 136352529055768) (lf 8707745989688981749780) (lf 11610988677)) (node (lf 3422855189) (lf 9150422809263519252496) (lf 3422855189) (lf 3422855189)) (node (lf 1925315) (lf 8264979110216524578862) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 1062972119552196658) (lf 8657969249) (lf 8657969249))) (node (node (lf 5704491029) (lf 107213927120940) (lf 1044946171204288548) (lf 5704491029)) (node (lf 1459221259480481796) (lf 1008901980485435416) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 119860592590926) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 1099005867393450088) (lf 3326247) (lf 3326247))) (node (node (lf 778263) (lf 15033983072) (lf 9002983978956046925866) (lf 778263)) (node (lf 1513271052884099088) (lf 783712102706954268) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507124990184) (lf 74773166424072) (lf 132507124990184) (lf 132507124990184)) (node (lf 3293523) (lf 7969876220142187741192) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666230281) (lf 138549404860483) (lf 765693303332306964) (lf 22541666230281)) (node (lf 59926403964941) (lf 7600761199080276983824) (lf 9002956974950468698186) (lf 59926403964941)) (node (lf 14698569931) (lf 100067101294636) (lf 14698569931) (lf 14698569931)) (node (lf 8255135803) (lf 122609640030244) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 8707908119275567382548) (lf 13892706439)) (node (lf 16577388723) (lf 1134986279256752144) (lf 16577388723) (lf 16577388723)) (node (lf 6778560549) (lf 1116988373153251374) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 909835982755938374) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 95663149309998) (lf 882796790993518630) (lf 12282159239)) (node (lf 1035945575395639430) (lf 15033171992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 123159932829786) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 6124985639985762959368) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 1008919579315667022) (lf 108857020432432) (lf 303139)) (node (lf 981902380672499858) (lf 131951865233436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 1098953083654234120) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 6272559594774731063308) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 8707529812508821061644) (lf 90117)) (node (lf 1400995) (lf 117658683621460) (lf 111056043720752) (lf 1400995)) (node (lf 64327403610195) (lf 1134992876326518812) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 76972189581324) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740061028098951421958) (lf 774708755769425936) (lf 972858889278357524) (lf 9740061028098951421958)) (node (lf 11068262641749675245580) (lf 9150287701274697891856) (lf 1098997064119550032) (lf 11068262641749675245580)) (node (lf 1843419) (lf 9297978762848117375020) (lf 1843419) (lf 1843419)) (node (lf 16846250203) (lf 129749620613156) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854093) (lf 981874339434151964) (lf 801731996492808228) (lf 26939175854093)) (node (lf 2039991) (lf 9150593946049359642640) (lf 2039991) (lf 2039991)) (node (lf 15906676933) (lf 9298167915131978907694) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 1004421477447696454) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 837769597188259894) (lf 972868784883105830) (lf 48929945329673)) (node (lf 58829174300683) (lf 963883575726948376) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788191944845590572) (lf 136354475212896) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 7969660047360073564168) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3342701) (lf 8707610877302113878028) (lf 1204363)) (node (lf 8486322024707362447522) (lf 1008923977362178134) (lf 1099005860212703280) (lf 8486322024707362447522)) (node (lf 47834326425623) (lf 95668786282536) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 1044912086343999500) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 765693305882492948) (lf 5033517067)) (node (lf 130853629149326) (lf 7600833256674315042832) (lf 130853629149326) (lf 130853629149326)) (node (lf 1827031) (lf 8855364991469339918380) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 122606955397162) (lf 16980549869) (lf 16980549869))) (node (node (lf 9731932296) (lf 13087604776) (lf 1098971775351734308) (lf 9731932296)) (node (lf 138001260044443) (lf 837761893560287256) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 1135007169977679926) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 1099000918181838922) (lf 3375385) (lf 3375385))) (node (node (lf 14698111123) (lf 1135007172595253302) (lf 9002956955159259398182) (lf 14698111123)) (node (lf 1941701) (lf 1080987063388209176) (lf 1941701) (lf 1941701)) (node (lf 7584210991) (lf 1080987063388209236) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 747672308155727880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 1044912086343614476) (lf 4630814725)) (node (lf 15637749927) (lf 1135030264486920288) (lf 9003056040948131495986) (lf 15637749927)) (node (lf 9076798002144061472918) (lf 123156577386536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 891794096455729172) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997286160605194) (lf 1597464) (lf 801722102901522452) (lf 9887652997286160605194)) (node (lf 11216124826914795094032) (lf 100065222246416) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 106994141370981130044981282) (lf 9150666019036560490540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 122610042732592) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 819749701120606252) (lf 1062947375842476068) (lf 14161436819)) (node (lf 565315) (lf 963864884028997656) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 1116994970223018042) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473695) (lf 1062964968028889170) (lf 3473695) (lf 3473695))) (node (node (lf 10537312397) (lf 1116999922454822970) (lf 8707664936990316838954) (lf 10537312397)) (node (lf 1071978770998051014) (lf 94568469331996) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722499121) (lf 122606687084582) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490127) (lf 945830694041813000) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 9002920912068589207564) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 981863889643962384) (lf 8707836088069808390212) (lf 6862972516324592599178)) (node (lf 12691900407449987498008) (lf 9150666016837537234984) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905641238745) (lf 6375735332) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301739535) (lf 774708756574732316) (lf 945837291111841812) (lf 5301739535)) (node (lf 169332575715348) (lf 119856431841296) (lf 169332575715348) (lf 169332575715348)) (node (lf 8929278100447367282850) (lf 117659421818926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 1004413780731969604) (lf 3227907) (lf 3227907))) (node (node (lf 10000416900) (lf 1008913530458210348) (lf 134148203872292) (lf 10000416900)) (node (lf 56630687948871) (lf 1008906378532012056) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 14362001492) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 630578717843881992) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 16644333688) (lf 972875381952888880) (lf 1237135)) (node (lf 63228026200147) (lf 9297942725255005323292) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 891787499385962504) (lf 1990771) (lf 1990771)) (node (lf 3408215) (lf 9002920909869565952008) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 76969035464716) (lf 155655)) (node (lf 1368103) (lf 123158389325908) (lf 1098989367538040880) (lf 1368103)) (node (lf 64327135158293) (lf 9150593952646429409308) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131123) (lf 76972189679628) (lf 8121131123) (lf 8121131123))) (node (node (lf 756683911430455428) (lf 10939924496) (lf 6272640663966070390804) (lf 756683911430455428)) (node (lf 15906218125) (lf 92368640737296) (lf 8707908156658962727000) (lf 15906218125)) (node (lf 2072801) (lf 8855274919476792344620) (lf 2072801) (lf 2072801)) (node (lf 2072701) (lf 122606686961702) (lf 2072701) (lf 2072701))) (node (node (lf 44531361882121) (lf 1080971123422527516) (lf 972868784883023908) (lf 44531361882121)) (node (lf 1531963) (lf 9298275985030361579536) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 102266795671606) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 1062972120894373958) (lf 3375377) (lf 3375377))) (node (node (lf 10330573015638421454856) (lf 927841589735833654) (lf 7969795171841569341478) (lf 10330573015638421454856)) (node (lf 12175328519691862294538) (lf 119852807913496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 138555109113976) (lf 16980484331) (lf 16980484331)) (node (lf 3391803) (lf 747672307484622856) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3441009) (lf 7305676342096147333132) (lf 1597587)) (node (lf 1384489) (lf 1135024766928781398) (lf 8707746006181656166450) (lf 1384489)) (node (lf 103367511432038939215052822) (lf 9150368779262130241576) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138554908754148) (lf 1099000914021089292) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476770955) (lf 92369915805720) (lf 801722100888240148) (lf 11476770955)) (node (lf 26941189365777) (lf 8855211853688846254096) (lf 26941189365777) (lf 26941189365777)) (node (lf 12986944728738332016672) (lf 1008900880974118956) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1056891) (lf 909820589593149482) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 111055640854564) (lf 5570207763)) (node (lf 2072763) (lf 963862685005709336) (lf 2072763) (lf 2072763)) (node (lf 1908841) (lf 9150593966940080570422) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 122610042732624) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 927843788759089210) (lf 8707908129171172032550) (lf 1286173)) (node (lf 129755929673868) (lf 1135039055815114776) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 8265123247394833252438) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 8560036922513145774088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8560090967907697573900) (lf 10000375941)) (node (lf 1400875) (lf 1135039060579942512) (lf 8707755023276515573828) (lf 1400875)) (node (lf 66526426882133) (lf 8855364989270316662824) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 81370236452884) (lf 2039929) (lf 2039929))) (node (node (lf 9731940491) (lf 117660831105048) (lf 8707664924895688933396) (lf 9731940491)) (node (lf 133603213631667) (lf 8855256889685120040976) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876163) (lf 100067235512366) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 882803389875388466) (lf 1958111) (lf 1958111))) (node (node (lf 1946329107) (lf 11543085091) (lf 1044942872669356068) (lf 1946329107)) (node (lf 1614019) (lf 1135001672419213336) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 8855446063959214129210) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 1044957723592818776) (lf 3195173) (lf 3195173))) (node (node (lf 270359) (lf 13826023502) (lf 8707746001783609655338) (lf 270359)) (node (lf 8781650092016033906830) (lf 8264916049926136627228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1004379691844468744) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3244369) (lf 1098953083654111240) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 89620667195420) (lf 1062926485121794060) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1134986279256260624) (lf 9002920943954426413126) (lf 8633913991695749628042)) (node (lf 136354476007638) (lf 6862972516317008347180) (lf 136354476007638) (lf 136354476007638)) (node (lf 1121531563521933528) (lf 122608700391460) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9731956875) (lf 819744752848519196) (lf 1098959680724140052) (lf 9731956875)) (node (lf 65424633258023) (lf 138548129792016) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 138550143057966) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1004421477313478724) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 1116999921515298860) (lf 1098997064119549988) (lf 3691192343)) (node (lf 12027736546106338197510) (lf 1008908577555300376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 16643981396) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 7453115184498247565320) (lf 3506479) (lf 3506479))) (node (node (lf 2214830105) (lf 113260637093966) (lf 107757508788272) (lf 2214830105)) (node (lf 102158438020456222141603906) (lf 102265050841116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 945830694914506760) (lf 7986896947) (lf 7986896947)) (node (lf 3277145) (lf 8560262102494514708488) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 76971182948364) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 136350381572180) (lf 134148203872304) (lf 88859811084653856798556166)) (node (lf 64327135043605) (lf 6420241649148895789096) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 1004410478438940684) (lf 8389599349) (lf 8389599349))) (node (node (lf 92368641532038) (lf 107212048072720) (lf 7453232284685629177876) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 8264898028930557345808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138553499271324) (lf 117659287601196) (lf 138553499271324) (lf 138553499271324)) (node (lf 1711438235534573676) (lf 1004413778718703654) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 82209907429036952849072140) (lf 1135014318951071772) (lf 93461709930532) (lf 82209907429036952849072140)) (node (lf 11585104751532957909018) (lf 10469212184) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 12214501430) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 945866978798223434) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 7969876236634862157862) (lf 3959660571)) (node (lf 129207314800843) (lf 138546787287064) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 1135020364117213262) (lf 16980517101) (lf 16980517101)) (node (lf 3522875) (lf 882780298319003656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 8707628891700623392780) (lf 1409359877)) (node (lf 26940786663433) (lf 1080983770423492698) (lf 9002920932959310135346) (lf 26940786663433)) (node (lf 135804250415303) (lf 8264961092519480180776) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 1004393986301149204) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 95668450738200) (lf 81369229557780) (lf 13624500363)) (node (lf 62125695688721) (lf 6862972500923845558288) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101313240) (lf 8265105209906579554348) (lf 15101313240) (lf 15101313240)) (node (lf 1007735) (lf 107758515421232) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 1080956277062393896) (lf 127550328537124) (lf 10134659219)) (node (lf 1417373) (lf 1116985074618007576) (lf 1417373) (lf 1417373)) (node (lf 108807751488355205487820840) (lf 113262180548666) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 129757338239056) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635340) (lf 963872585778118714) (lf 891806189405732906) (lf 1279039888305635340)) (node (lf 61028331806791) (lf 6862945485923151052828) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 9298167937122211463254) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 7969759126551875895304) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8707745985290935238668) (lf 1105927)) (node (lf 32438747488267) (lf 756683904919994384) (lf 9002920942854914785348) (lf 32438747488267)) (node (lf 66526426882073) (lf 1116985074618368040) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710259515480) (lf 1044916484390510612) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731940485) (lf 131952334995480) (lf 7748515297854340235284) (lf 9731940485)) (node (lf 1089971177395601554) (lf 837748701165731856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892547) (lf 9150404811357684154414) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 122607492530226) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677893637) (lf 927836092177694764) (lf 972886377069330468) (lf 1677893637)) (node (lf 1613893) (lf 927837185984806936) (lf 1613893) (lf 1613893)) (node (lf 1117024664621449384) (lf 9298239979323086733370) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162407) (lf 1099000919121363032) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 14362894422) (lf 1044928579018293290) (lf 221199)) (node (lf 62128917192721) (lf 6715398554930970476572) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991730552880) (lf 122604673597448) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3162451) (lf 8560090965708674318344) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 117658683621443) (lf 8707908114877520871436) (lf 13745036271623)) (node (lf 59926672416811) (lf 6715317483540607893520) (lf 8707908146763358076998) (lf 59926672416811)) (node (lf 12765570287405265141786) (lf 8855220876281263800364) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615707) (lf 6375997476) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 10940022812) (lf 8560262109091584475156) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 9298086833846011674640) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315693605) (lf 9150512897748741242926) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1062972120760156228) (lf 3227913) (lf 3227913))) (node (node (lf 5838921751) (lf 11678277678) (lf 765703199339659302) (lf 5838921751)) (node (lf 1035945575865442498) (lf 688152) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722712109) (lf 131955757547606) (lf 62129722712109) (lf 62129722712109)) (node (lf 3244337) (lf 8707493781512778776584) (lf 3244337) (lf 3244337))) (node (node (lf 6509830169) (lf 981897979403911246) (lf 1062957271447273520) (lf 6509830169)) (node (lf 120410953375891) (lf 117658213859356) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 1044957718224109576) (lf 16577896691) (lf 16577896691)) (node (lf 3539291) (lf 9003056017858387312648) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1098955282677268492) (lf 1138823)) (node (lf 96218610196615) (lf 138551552344148) (lf 1044953867785797680) (lf 96218610196615)) (node (lf 48934106587207) (lf 8264916056523206393896) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566549) (lf 76972189941772) (lf 8389566549) (lf 8389566549))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 8707610881700160389140) (lf 2885787659)) (node (lf 131403384971407) (lf 6420241635954756255760) (lf 131403384971407) (lf 131403384971407)) (node (lf 778327) (lf 136350985551916) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 1004421475300212774) (lf 16980599029) (lf 16980599029))) (node (node (lf 79724123619464) (lf 878301994170105896) (lf 93463857414180) (lf 79724123619464)) (node (lf 16845856947) (lf 1116978477548142616) (lf 16845856947) (lf 16845856947)) (node (lf 15638257863) (lf 138550679928886) (lf 15638257863) (lf 15638257863)) (node (lf 3490067) (lf 1044946171204460618) (lf 3490067) (lf 3490067))) (node (node (lf 85232590957988797898440714) (lf 1080963977066709046) (lf 8560199068592405823526) (lf 85232590957988797898440714)) (node (lf 13624713357) (lf 1135024762163740696) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 1080981565829988436) (lf 16980484269) (lf 16980484269)) (node (lf 3195205) (lf 972852292208590856) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3277175) (lf 891789696731316236) (lf 2483134469)) (node (lf 57727649128485) (lf 1080987068958376032) (lf 1098976173398556722) (lf 57727649128485)) (node (lf 135804116066455) (lf 113260972589096) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 801722103908155412) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 102265520603160) (lf 1062930883168043028) (lf 15944059559941)) (node (lf 62125695639569) (lf 8855220860888101011472) (lf 62125695639569) (lf 62125695639569)) (node (lf 942183) (lf 9150566939844758159404) (lf 942183) (lf 942183)) (node (lf 974943) (lf 111057050353712) (lf 974943) (lf 974943))) (node (node (lf 12013723795) (lf 1134999476013858856) (lf 891810587452260388) (lf 12013723795)) (node (lf 516155) (lf 837764092583575576) (lf 516155) (lf 516155)) (node (lf 13282196226605860028456) (lf 136351925076026) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522845) (lf 972892974609006674) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 1008908582051905594) (lf 1044928579018031146) (lf 10537361557)) (node (lf 100949364644900102929432590) (lf 8264898035527627112476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 9298240000213807661152) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 882780298319101960) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 8707754992490189996044) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 837748699420622864) (lf 1098986069003206724) (lf 90068884478223274941366282)) (node (lf 66526963769369) (lf 9298122875837170237480) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130805) (lf 1098959680724262932) (lf 16712130805) (lf 16712130805))) (node (node (lf 11611119757) (lf 138549404860440) (lf 9002893894868871446548) (lf 11611119757)) (node (lf 7852154917) (lf 9297996761853464100880) (lf 7852154917) (lf 7852154917)) (node (lf 1925283) (lf 8855274920576303972398) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1098976173398679602) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 963864889196724268) (lf 1098989367538040868) (lf 83418980732527781374738436)) (node (lf 11953940565910645915652) (lf 1080959575597105176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 123159127523406) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 1099008059235991647) (lf 3162411) (lf 3162411))) (node (node (lf 778255) (lf 16107044899) (lf 8707908131370195288106) (lf 778255)) (node (lf 1513271053890756624) (lf 8043564128240474112028) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507124990184) (lf 122604673695752) (lf 132507124990184) (lf 132507124990184)) (node (lf 3391829) (lf 8707745983091911983112) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 89619861536784) (lf 81367081975828) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 702640712344371216) (lf 9002983996548232970314) (lf 26941055082509)) (node (lf 16846119123) (lf 819749695819005996) (lf 16846119123) (lf 16846119123)) (node (lf 16980599003) (lf 118753631862820) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 89620667334684) (lf 9003056024455457079316) (lf 13892968591)) (node (lf 12282290327) (lf 8855401004873196158992) (lf 12282290327) (lf 12282290327)) (node (lf 15906709733) (lf 1135002771931168814) (lf 15906709733) (lf 15906709733)) (node (lf 3391755) (lf 1004413780866187334) (lf 3391755) (lf 3391755))) (node (node (lf 14429642887) (lf 107214061338670) (lf 891803990382477350) (lf 14429642887)) (node (lf 8486466157489704943750) (lf 16107044888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792429613) (lf 131956025983066) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506485) (lf 666607514862911496) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 1080977171206242382) (lf 972886377069330480) (lf 319523)) (node (lf 1089988771729391762) (lf 136349911810076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 1098953083654496264) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 666609713886167052) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 9002677717688710758412) (lf 286725)) (node (lf 1466531) (lf 117660831105108) (lf 972888576092618800) (lf 1466531)) (node (lf 48933972369429) (lf 8265105201110486532124) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 122604942032908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9740061028098951421956) (lf 878296495001272336) (lf 1044916484390027284) (lf 9740061028098951421956)) (node (lf 11611234445) (lf 9297861653864642740240) (lf 1099008059235991632) (lf 11611234445)) (node (lf 16980386011) (lf 102266124582956) (lf 16980386011) (lf 16980386011)) (node (lf 16846250171) (lf 129757338239012) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 882796790993436708) (lf 26939175854089)) (node (lf 16711606441) (lf 9298167898639304491024) (lf 16711606441) (lf 16711606441)) (node (lf 16443547845) (lf 9150666020136072118318) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1044943972181205062) (lf 3244301) (lf 3244301))) (node (node (lf 10330320810210796666888) (lf 878304194132918326) (lf 1044926379994775590) (lf 10330320810210796666888)) (node (lf 12175328519692063694914) (lf 1008919572671741976) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 138553498501216) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506487) (lf 8559955857719852957704) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3285391) (lf 9002758782482003574796) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1080981569252753494) (lf 1099008059235991600) (lf 8486285992611741450374)) (node (lf 65426781003799) (lf 783718699776720936) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982863588) (lf 1044957718492545036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 80396297311661228071944203) (lf 1134996725959720976) (lf 7969759133148945661972) (lf 80396297311661228071944203)) (node (lf 130853629116558) (lf 774698306382430224) (lf 130853629116558) (lf 130853629116558)) (node (lf 1827023) (lf 9150512896649229615148) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 1004400584847409194) (lf 16980549869) (lf 16980549869))) (node (node (lf 1204243) (lf 927833893154439208) (lf 97859890708516) (lf 1204243)) (node (lf 1126002723126591642) (lf 11274616856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 8855401025763917086774) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 115455096930384) (lf 3408153) (lf 3408153))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 8560262118987189125158) (lf 12550627467)) (node (lf 1613965) (lf 1117015860944044056) (lf 1613965) (lf 1613965)) (node (lf 7449731119) (lf 1117015860944044116) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 7231871349203642138632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1062926485121531916) (lf 9463472261)) (node (lf 128104447402121) (lf 1117024659922944112) (lf 9003074055346641010738) (lf 128104447402121)) (node (lf 9076798001593970114710) (lf 131952670539816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1004411578487455764) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997285959254020) (lf 113262784528408) (lf 7748434233061047418900) (lf 9887652997285959254020)) (node (lf 11216124826914660876304) (lf 819734302656217104) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1892581) (lf 9298239971626505338924) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 129749620351024) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 878301994438541356) (lf 1098976173398310948) (lf 7748434236364146507923)) (node (lf 581699) (lf 1008900880973791256) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 1135009369000935482) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 1062972121699680338) (lf 3490079) (lf 3490079))) (node (node (lf 1286293) (lf 1135009371618508858) (lf 9002812842170206535722) (lf 1286293)) (node (lf 999912930287337614) (lf 7600833263271384809500) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084153425) (lf 122609640030271) (lf 70926084153425) (lf 70926084153425)) (node (lf 3539279) (lf 972852292208689160) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 945832893065330700) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 1008885487810838544) (lf 9002983993249698086980) (lf 8633913991695816810658)) (node (lf 136904298930391) (lf 9298239969427482083368) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114409) (lf 14965669924) (lf 16712114409) (lf 16712114409))) (node (node (lf 5301723147) (lf 878296495806578716) (lf 972858889278717972) (lf 5301723147)) (node (lf 169332575600660) (lf 123154966773776) (lf 169332575600660) (lf 169332575600660)) (node (lf 1876069) (lf 123156980039726) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 107758515519556) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 1080958479508570156) (lf 1098993765584617508) (lf 85771907383428)) (node (lf 47834057990151) (lf 1080963973643681816) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 14630469716) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 6567671468958578475016) (lf 3408175) (lf 3408175))) (node (node (lf 1826967) (lf 16644595832) (lf 1044932977064558640) (lf 1826967)) (node (lf 63228026216531) (lf 100066027552796) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 1004411577682149384) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 972852292208951304) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3424615) (lf 801717702841630732) (lf 286727)) (node (lf 30239724216359) (lf 131952334995540) (lf 118753162035248) (lf 30239724216359)) (node (lf 64327403610181) (lf 9298167905236374257692) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 122604942131212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79174032212100) (lf 13087408144) (lf 747678905225494548) (lf 79174032212100)) (node (lf 129753983303820) (lf 756683907872915472) (lf 9003056061838852423768) (lf 129753983303820)) (node (lf 1843357) (lf 9150422824656682041388) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227619436) (lf 1004400584578973734) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 44533509398541) (lf 1116982328255512604) (lf 1044926379994693668) (lf 44533509398541)) (node (lf 67623924883483) (lf 756690501989793816) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274535) (lf 837769591886659638) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 1098987168514957382) (lf 3408145) (lf 3408145))) (node (node (lf 10330573015638421438472) (lf 927848737836482614) (lf 9002812839971183280166) (lf 10330573015638421438472)) (node (lf 14698537163) (lf 123151745450008) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 981897974504915022) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 765686706262540296) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 765688907835981836) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1008926174237950042) (lf 9002893911361545863218) (lf 26940786663461)) (node (lf 119311441748167) (lf 9297942731852075089960) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555110105316) (lf 81370236092436) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624254603) (lf 107213658325016) (lf 882786895388868628) (lf 13624254603)) (node (lf 62125695688749) (lf 9150359758868735950864) (lf 62125695688749) (lf 62125695688749)) (node (lf 12987084341976450662432) (lf 1080958476085788716) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 1062942977796333610) (lf 1056887) (lf 1056887))) (node (node (lf 3422773267) (lf 1008898686447255592) (lf 5369102372) (lf 3422773267)) (node (lf 12550774941) (lf 981877083783626776) (lf 12550774941) (lf 12550774941)) (node (lf 66528037642343) (lf 9298167919530025418806) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 127550328922192) (lf 3522841) (lf 3522841))) (node (node (lf 10477894764999764770828) (lf 927848738104918074) (lf 9003056034351061729318) (lf 10477894764999764770828)) (node (lf 1695823) (lf 1135043453861691416) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 9150566962934502342742) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 8707610875103090622472) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 8707664920497642422284) (lf 13221601413)) (node (lf 32438747504683) (lf 1135043456478969976) (lf 9002902928456405270596) (lf 32438747504683)) (node (lf 48934106603545) (lf 981877083783987240) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077785) (lf 122605479264276) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11610988683) (lf 119859854393368) (lf 9002812830075578630164) (lf 11610988683)) (node (lf 133603213598867) (lf 9150404794865009737744) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876131) (lf 819750795330633774) (lf 1876131) (lf 1876131)) (node (lf 137455464202462) (lf 1004410480989077554) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 5704425491) (lf 11544059948) (lf 1062957271447273508) (lf 5704425491)) (node (lf 1630403) (lf 819750793317302296) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 9150593969139103825978) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227941) (lf 1062968266563772504) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 1335380) (lf 8560181056392919564330) (lf 270351)) (node (lf 62128917192783) (lf 8855211860285916020764) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184944) (lf 666607518017028104) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3260753) (lf 7231925392399170682888) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355901063) (lf 92369916026920) (lf 1098955282677628940) (lf 13355901063)) (node (lf 1417261) (lf 6198808649475800924176) (lf 1044943972181082182) (lf 1417261)) (node (lf 16644776150) (lf 95669054717996) (lf 16644776150) (lf 16644776150)) (node (lf 2056315) (lf 108858027065380) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 7969939277134040809492) (lf 9731956871)) (node (lf 65424633159703) (lf 8265069165716397735952) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258149) (lf 927837186387722286) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1044942872669577284) (lf 3350935) (lf 3350935))) (node (node (lf 5838675991) (lf 1135001675037114412) (lf 1062977062656868388) (lf 5838675991)) (node (lf 12027736550504384708614) (lf 1080966172666970136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 16912449620) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 630578719991365640) (lf 3522863) (lf 3522863))) (node (node (lf 2214830097) (lf 113262784577614) (lf 945863679390810160) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 8855274910680699322396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 1004418174752014344) (lf 8255332435) (lf 8255332435)) (node (lf 3359067) (lf 8707836055084459556872) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 972854491231846412) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 136347495596099) (lf 1044950569250865200) (lf 88859811120682653817520134)) (node (lf 12544308436063486623812) (lf 94569274638376) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131109) (lf 891789698409218060) (lf 8121131109) (lf 8121131109))) (node (node (lf 92368641532036) (lf 963859940119330832) (lf 7748380189865518874644) (lf 92368641532036)) (node (lf 91277957943850287122137102) (lf 8855193839290336739344) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1826911) (lf 119858310889516) (lf 1826911) (lf 1826911)) (node (lf 1711438235534524524) (lf 91265841102886) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 82209907429036952849072136) (lf 774711505823563816) (lf 801734195516096548) (lf 82209907429036952849072136)) (node (lf 11585104751532957843482) (lf 927827290380009496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108203214782563847118569510) (lf 123157516910646) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522833) (lf 1004418179181199434) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 8560172046994641551398) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 1008923970718318616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 8855446074954330406990) (lf 16175177901) (lf 16175177901)) (node (lf 3350935) (lf 891787497707962376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 9002776796880513089548) (lf 2483101701)) (node (lf 57727649128487) (lf 1135026963804553306) (lf 972875381953134642) (lf 57727649128487)) (node (lf 119311441649815) (lf 102265856147496) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1004396185324437524) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 107214061027352) (lf 945837291111579668) (lf 7453250302387237781643)) (node (lf 26941055115281) (lf 95667175669776) (lf 26941055115281) (lf 26941055115281)) (node (lf 843877) (lf 8855401020266358947884) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 122608700391472) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 129749620228132) (lf 10403094675)) (node (lf 2072749) (lf 1134999473395925016) (lf 2072749) (lf 2072749)) (node (lf 13282160193960349040680) (lf 12482936890) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440925) (lf 134148203872319) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 963877535123947578) (lf 909820588183650346) (lf 1279038238836817932)) (node (lf 61028197556295) (lf 92369446043676) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 9298239994716249522262) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 8560054936911655288840) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 9002893890470824935436) (lf 2617319431)) (node (lf 58827831894059) (lf 774698303697911824) (lf 972885277557784644) (lf 58827831894059)) (node (lf 66526963769429) (lf 1134999473396285480) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 1044957719029415956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537279629) (lf 131954482479128) (lf 7969876226739257507860) (lf 10537279629)) (node (lf 1089973376418857106) (lf 8264979093723850162192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892515) (lf 9297978763947629002798) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 1004418177570586674) (lf 8658034801) (lf 8658034801))) (node (node (lf 5704458261) (lf 927848737165393964) (lf 1098987168514752548) (lf 5704458261)) (node (lf 1459221260487139394) (lf 95663149137944) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 13825114190) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 1062977062656868447) (lf 3227943) (lf 3227943))) (node (node (lf 778267) (lf 14631329882) (lf 1062942977796210730) (lf 778267)) (node (lf 1513271053890756686) (lf 95667980976156) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279994892218925104) (lf 1004393985495842824) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3227987) (lf 9002812823478508863496) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541129293831) (lf 119857706909763) (lf 9003074034455920082956) (lf 22541129293831)) (node (lf 24741897609229) (lf 6862891436130552741904) (lf 1044946171204337738) (lf 24741897609229)) (node (lf 12765696389844703002650) (lf 9150368781461153497132) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 14965932068) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 13087506460) (lf 8707836061681529323540) (lf 13892706443)) (node (lf 12282388647) (lf 1080943082922999824) (lf 12282388647) (lf 12282388647)) (node (lf 7852564549) (lf 1008901980485746734) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 1098986069003329604) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 13087653934) (lf 8707628905994274553894) (lf 12282159251)) (node (lf 963883583311200390) (lf 14362001432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792478765) (lf 136353804124246) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375413) (lf 9002641686692668473352) (lf 3375413) (lf 3375413))) (node (node (lf 6509830161) (lf 981897981551394894) (lf 1098986069003108400) (lf 6509830161)) (node (lf 133605092909203) (lf 119857237147676) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 1062924286098661384) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 666609713080860684) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 747674507178983436) (lf 1204359)) (node (lf 127005338443943) (lf 981902377450422358) (lf 1062968266563715120) (lf 127005338443943)) (node (lf 65426915254355) (lf 8855211866882985787432) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434676557187077582389332) (lf 945832893937762316) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033271307) (lf 1008895936393117712) (lf 9002758786880050085908) (lf 5033271307)) (node (lf 131403384938639) (lf 6715389541134645952528) (lf 131403384938639) (lf 131403384938639)) (node (lf 778319) (lf 138550008840236) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 1062972118746890278) (lf 16980599021) (lf 16980599021))) (node (node (lf 79724123619464) (lf 837761900606865448) (lf 972870983906312228) (lf 79724123619464)) (node (lf 12550758555) (lf 774711497837576216) (lf 12550758555) (lf 12550758555)) (node (lf 15638257831) (lf 981884780365381686) (lf 15638257831) (lf 15638257831)) (node (lf 3522835) (lf 1062960569982378058) (lf 3522835) (lf 3522835))) (node (node (lf 12550643867) (lf 1080971125167358006) (lf 972868784883367974) (lf 12550643867)) (node (lf 1941707) (lf 1008926169741606936) (lf 1941707) (lf 1941707)) (node (lf 9298240007368016167084) (lf 1135024762163740756) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227973) (lf 1044909887320260616) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3309943) (lf 909804095509233676) (lf 4630618117)) (node (lf 57727112224777) (lf 1117015863829921888) (lf 9002956961756329164850) (lf 57727112224777)) (node (lf 9076798002144061571270) (lf 11274977320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1004400583371014164) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 107214866432024) (lf 1098959680723877908) (lf 24740957921293)) (node (lf 11215841098488869093392) (lf 9150368766067990708240) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 843843) (lf 8855446056262632734764) (lf 843843) (lf 843843)) (node (lf 909407) (lf 6375997488) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 1135014319756378152) (lf 97861903990820) (lf 14161207443)) (node (lf 516151) (lf 11543085080) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 138550948364346) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 1004421478253002834) (lf 3359007) (lf 3359007))) (node (node (lf 10537361549) (lf 1008913531397734458) (lf 1062942977795948586) (lf 10537361549)) (node (lf 131405532717255) (lf 8855193845887406506012) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 9298276029010826690656) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359055) (lf 891787497708060680) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 9002902897670079692812) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9663873040) (lf 7969939303522319876164) (lf 90068884532266470469812234)) (node (lf 12691900407449987498068) (lf 8855446054063609479208) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775456473) (lf 1099000914557960212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6346382602072256233604) (lf 138551552344088) (lf 9002902902068126203924) (lf 6346382602072256233604)) (node (lf 7852154901) (lf 113259361976336) (lf 7852154901) (lf 7852154901)) (node (lf 1990851) (lf 9150422825756193669166) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1099000916571226162) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 963877534184423468) (lf 118753162035236) (lf 85771907383428)) (node (lf 11953940565910645915652) (lf 1116988373152940056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 131955220676686) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1099008066416705644) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 9003074050948594499626) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 8264925057125391384604) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 1004400582565707784) (lf 16175186156) (lf 16175186156)) (node (lf 3490133) (lf 8707754990291166740488) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 734172510832263184) (lf 882786895388770324) (lf 9739988966106397196292)) (node (lf 59926672416805) (lf 8043483056850111528976) (lf 1098993765584617552) (lf 59926672416805)) (node (lf 16846119115) (lf 8264961094718503436332) (lf 16846119115) (lf 16846119115)) (node (lf 16980598971) (lf 122610042732580) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 107212853379100) (lf 9003074038853966594068) (lf 7600842263877932630150)) (node (lf 16577388711) (lf 8855419019271705673744) (lf 16577388711) (lf 16577388711)) (node (lf 16443580645) (lf 9298122879135705120814) (lf 16443580645) (lf 16443580645)) (node (lf 3440907) (lf 108858027147334) (lf 3440907) (lf 3440907))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 909818389160394790) (lf 14429905047)) (node (lf 1663051) (lf 16643981336) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 136354072559706) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522869) (lf 6567707497755597504520) (lf 3522869) (lf 3522869))) (node (node (lf 352291) (lf 1080977173353726030) (lf 1044943972181000240) (lf 352291)) (node (lf 1089990970752647314) (lf 138548935098396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1099000913752653832) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 6567707499954620760076) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3260771) (lf 747674506507878412) (lf 548869)) (node (lf 3020234789) (lf 119857706909780) (lf 1044946171204288560) (lf 3020234789)) (node (lf 64327135158341) (lf 8855401011470265925660) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1004393985764278284) (lf 2007157) (lf 2007157))) (node (node (lf 92918464454791) (lf 819744752043212816) (lf 1062930883167944724) (lf 92918464454791)) (node (lf 15906218155) (lf 6346436645261274316816) (lf 8707836095766389784658) (lf 15906218155)) (node (lf 2072795) (lf 837764094328520748) (lf 2072795) (lf 2072795)) (node (lf 16846119099) (lf 134148203995172) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 1008913529384468508) (lf 909818389160312868) (lf 18143082815497)) (node (lf 2039977) (lf 9150666003643397701648) (lf 2039977) (lf 2039977)) (node (lf 1099008067021611204) (lf 9298239972726016966702) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 1044957722384859206) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421454868) (lf 12215148598) (lf 1062940778772693030) (lf 10330573015638421454868)) (node (lf 12175256455500754599946) (lf 1135020364117164056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 136355548954736) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522871) (lf 8707529810309797806088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3375473) (lf 765688905688498188) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1080981571400237142) (lf 7969876243231931924530) (lf 8486322021408760414342)) (node (lf 65426780905495) (lf 8264925063722461151272) (lf 65426780905495) (lf 65426780905495)) (node (lf 138555110105330) (lf 1062926485121916940) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9597722763) (lf 89620666875928) (lf 8707628896098669903892) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7895981161854204739600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843297) (lf 9298086849239174463532) (lf 1843297) (lf 1843297)) (node (lf 2072821) (lf 882798991828877354) (lf 2072821) (lf 2072821))) (node (node (lf 1812111379) (lf 927848736896958504) (lf 107756703318052) (lf 1812111379)) (node (lf 1532077) (lf 927833887449874456) (lf 1532077) (lf 1532077)) (node (lf 15503777959) (lf 8855419040162426601526) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 122609640030288) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 12483584058) (lf 8707836071577133973542) (lf 14698373275)) (node (lf 15906414733) (lf 1135030259721961496) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 1117024657037197396) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 747672310303211528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 1098955282677366796) (lf 10000343173)) (node (lf 15637749897) (lf 1117024662070427760) (lf 891820483728162884) (lf 15637749897)) (node (lf 1777753) (lf 136350717116456) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 909808494965243924) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652997286160605188) (lf 13086916632) (lf 7969795161945964691476) (lf 9887652997286160605188)) (node (lf 1466419) (lf 8043600150440423374864) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 9298276000423524368428) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 129749620613168) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 837764099630121004) (lf 107757508788260) (lf 1220629)) (node (lf 614467) (lf 1080958476085461016) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 8855401027962940342330) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 1098993765584617535) (lf 3522847) (lf 3522847))) (node (node (lf 1286285) (lf 1135014320964337722) (lf 882798990822244394) (lf 1286285)) (node (lf 1071978770998050958) (lf 774704903452196892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129454063665) (lf 122610042732607) (lf 62129454063665) (lf 62129454063665)) (node (lf 3178833) (lf 1044909887320358920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 972854491232206860) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1080943082922508304) (lf 8707908145663846449220) (lf 8633859947400709554314)) (node (lf 136354476007638) (lf 9298275998224501112872) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712114393) (lf 122607492284452) (lf 16712114393) (lf 16712114393))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 1044916484390387732) (lf 5301723143)) (node (lf 1499191) (lf 131951059927056) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 131953073193006) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 122608700489796) (lf 3293443) (lf 3293443))) (node (node (lf 10470203524) (lf 1080971124496269356) (lf 1044953867785797668) (lf 10470203524)) (node (lf 12027736550504854511682) (lf 12482723864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 15033172052) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 7231754255613330292744) (lf 3440943) (lf 3440943))) (node (node (lf 1826959) (lf 16912769148) (lf 1062947375842476080) (lf 1826959)) (node (lf 63227757748243) (lf 819740899725983772) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 909801897895477256) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 1044909887320621064) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 882782497342259212) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 131954482479188) (lf 127550328799280) (lf 56628540153895)) (node (lf 48933972254741) (lf 9150666010240467468316) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 1004400582834143244) (lf 8389566579) (lf 8389566579))) (node (node (lf 756683911430455428) (lf 927831143100301328) (lf 6567788569145960087572) (lf 756683911430455428)) (node (lf 1433647) (lf 7895963147455695224848) (lf 9003074085033454960744) (lf 1433647)) (node (lf 16980385949) (lf 113261241024556) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227619436) (lf 1004410480183771174) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 44533509398537) (lf 1116999920441557020) (lf 1062940778772611108) (lf 44533509398537)) (node (lf 11584834533905444192282) (lf 774704900767711256) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7986798663) (lf 8855274924974350483510) (lf 7986798663) (lf 7986798663)) (node (lf 3440913) (lf 1099000917913403462) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 100066497560630) (lf 882796791798988838) (lf 1269787)) (node (lf 15772278987) (lf 131948912214040) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 1080977167783460942) (lf 16175177957) (lf 16175177957)) (node (lf 3473723) (lf 74770012209160) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7969759128750899150860) (lf 1089541)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 9002902918560800620594) (lf 22542605918217)) (node (lf 135804250415315) (lf 100066832859176) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 122605478903828) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476787339) (lf 94568939094040) (lf 891794094777827348) (lf 11476787339)) (node (lf 26941189333009) (lf 9297933711458680799248) (lf 26941189333009) (lf 26941189333009)) (node (lf 12987084341976450596896) (lf 1116987273641623596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056879) (lf 1062972119015325738) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 1008913530189774888) (lf 115454224236580) (lf 5570453523)) (node (lf 16980074669) (lf 1008898681950502936) (lf 16980074669) (lf 16980074669)) (node (lf 66528037642281) (lf 9150666024534118629430) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244315) (lf 127558314950736) (lf 3244315) (lf 3244315))) (node (node (lf 10477894764999764770828) (lf 102265520816186) (lf 801734195516145706) (lf 10477894764999764770828)) (node (lf 44535523139655) (lf 6346436651858344083484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 8855446079352376918102) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 9002758780282980319240) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 9002812825677532119052) (lf 13221666949)) (node (lf 25841543503883) (lf 1135043458626453624) (lf 909834882237677636) (lf 25841543503883)) (node (lf 66526963769431) (lf 1008898681950863400) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621024345) (lf 1004418175557320724) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 86321394720901) (lf 123156241842200) (lf 7305793440084505690132) (lf 86321394720901)) (node (lf 837769598262853778) (lf 9297978747454954586128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925351) (lf 8264961095818015064110) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 1004411580500721714) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946361877) (lf 11543273516) (lf 1098986069003108388) (lf 1946361877)) (node (lf 1663171) (lf 837765192095219736) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 9298167921729048674362) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 1062972122102333528) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 1597524) (lf 8560199070791429079082) (lf 778273)) (node (lf 53331750412305) (lf 9150359765465805717532) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225344864161882050265136) (lf 1004384089891045384) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3293521) (lf 801715505831755784) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 94568939282476) (lf 8707836057283482812428) (lf 13356032135)) (node (lf 26941055131685) (lf 6346382602065745772560) (lf 1098987168514834502) (lf 26941055131685)) (node (lf 136354476007638) (lf 783720898799976492) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615731) (lf 122608834625572) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 8707809040083765051412) (lf 11745239183)) (node (lf 11437260579116744491030) (lf 8855364976076177129488) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852630117) (lf 7896134300734210031662) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1044957722250641476) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 1135014320024813612) (lf 1099005860212703268) (lf 3691175955)) (node (lf 127008023109831) (lf 1116994970222805016) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 119861129461846) (lf 1941613) (lf 1941613)) (node (lf 3178801) (lf 7969624018563054534664) (lf 3178801) (lf 3178801))) (node (node (lf 6509830173) (lf 963883580894396494) (lf 972885277557686320) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 113260167282716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 1004421473286946824) (lf 8255332403) (lf 8255332403)) (node (lf 3391835) (lf 9002983960264349253640) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1044912086343516172) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 136352529055828) (lf 1062964968028782640) (lf 88859811120685952352403462)) (node (lf 12544308436063486623764) (lf 7600833269868454576168) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131093) (lf 1004411577950584844) (lf 8121131093) (lf 8121131093))) (node (node (lf 1138699) (lf 963877532305375248) (lf 7969741118750436147220) (lf 1138699)) (node (lf 96218744414351) (lf 9150341744470226436112) (lf 96218744414351) (lf 96218744414351)) (node (lf 794719) (lf 123156845821996) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 122606687223846) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 82209907429036952849055752) (lf 878296496611885096) (lf 882798990016725028) (lf 82209907429036952849055752)) (node (lf 12550824107) (lf 1008892084880637976) (lf 12550824107) (lf 12550824107)) (node (lf 16040927463) (lf 131953610063926) (lf 16040927463) (lf 16040927463)) (node (lf 3358995) (lf 972888576562495562) (lf 3358995) (lf 3358995))) (node (node (lf 3959644179) (lf 1008906383028650038) (lf 8707745999584586399782) (lf 3959644179)) (node (lf 1663173) (lf 1080981565829988376) (lf 1663173) (lf 1663173)) (node (lf 16980484325) (lf 9298167932724164952142) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 909801896485879816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 801717702841729036) (lf 4630585349)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 1044932977064804402) (lf 57727112241161)) (node (lf 135804250415255) (lf 837761895305265192) (lf 135804250415255) (lf 135804250415255)) (node (lf 113038991888536552793096246) (lf 81370236190740) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 100066497314840) (lf 972858889278455828) (lf 1155085)) (node (lf 62125695672361) (lf 783705505637187600) (lf 62125695672361) (lf 62125695672361)) (node (lf 876645) (lf 9150548925446248644652) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 108858027065392) (lf 1007711) (lf 1007711))) (node (node (lf 12013707411) (lf 1116985077504344104) (lf 134148203610148) (lf 12013707411)) (node (lf 2072733) (lf 783720896249823256) (lf 2072733) (lf 2072733)) (node (lf 13282196222757368004648) (lf 123157785346106) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473693) (lf 134148203995216) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305586188) (lf 981886984287633466) (lf 93463857463338) (lf 1279039888305586188)) (node (lf 43435743043599) (lf 756690504942682140) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 9150593986731289870426) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 8707628889501600137224) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 891789697402585100) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 783705503086870544) (lf 1044942872669454404) (lf 90067113590792198824411146)) (node (lf 53332287332377) (lf 8265105207707556298792) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872528070710259417176) (lf 1062930883168428052) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11611021453) (lf 136350381572120) (lf 8560172037099036901396) (lf 11611021453)) (node (lf 8929061901273685835922) (lf 8855274904083629555728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 837765193840148526) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 1004421476105519154) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946329093) (lf 94568939421740) (lf 972888576092618788) (lf 1946329093)) (node (lf 1459212463387459588) (lf 981880382318559256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742795) (lf 117661569302606) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1099005860212703327) (lf 3309863) (lf 3309863))) (node (node (lf 188431) (lf 15033720928) (lf 8707836073776157229098) (lf 188431)) (node (lf 1513262256791076880) (lf 7600842270470639566876) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192107241) (lf 74771018940424) (lf 132507192107241) (lf 132507192107241)) (node (lf 3277139) (lf 882780299124572168) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 123156241842243) (lf 747678904554389524) (lf 13745036271621)) (node (lf 59926403964965) (lf 85771570872336) (lf 1098989367538090058) (lf 59926403964965)) (node (lf 12765696389844702937114) (lf 9297942734051098345516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255332443) (lf 115455096930340) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222791) (lf 927831143905607708) (lf 9002983966861419020308) (lf 11745222791)) (node (lf 12282388631) (lf 1116971880478834704) (lf 12282388631) (lf 12282388631)) (node (lf 7852564517) (lf 1080959575597416494) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1099000917779185732) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 95663149137955) (lf 801731996492890150) (lf 14429642899)) (node (lf 1035941177349128326) (lf 14630469656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 138552827412566) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391797) (lf 666607514057605128) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1008919577168183374) (lf 909835981346619440) (lf 1335331)) (node (lf 1089990970954113218) (lf 123155772080156) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 1062972116733624328) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 6124985642184786214924) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 747674509326467084) (lf 1335431)) (node (lf 100617059360903) (lf 981902379597906006) (lf 1098997064119550000) (lf 100617059360903)) (node (lf 65426915254343) (lf 9150359772062875484200) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028083) (lf 1004418175020449804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885902347) (lf 1080953530431176720) (lf 765693303735009300) (lf 2885902347)) (node (lf 96218677297294) (lf 6862963493724590800912) (lf 96218677297294) (lf 96218677297294)) (node (lf 1843423) (lf 927836086876094508) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 1098969576328912934) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731948684) (lf 878304193193394216) (lf 1044928579017981988) (lf 9731948684)) (node (lf 16845856939) (lf 783718697226534936) (lf 16845856939) (lf 16845856939)) (node (lf 16040911047) (lf 1080963973643927606) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1098989367538040895) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 1116992774085738550) (lf 1044926379995037734) (lf 14698127515)) (node (lf 1663117) (lf 1080983764853276696) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 1117012562409111636) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 1062924286098178056) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 76971183046668) (lf 2483200005)) (node (lf 57727649128457) (lf 1117015865977405536) (lf 9002983983354093436978) (lf 57727649128457)) (node (lf 8191327264458147414166) (lf 117659019165736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 882786897200971796) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 286744) (lf 7231925398996240449556) (lf 9887580933094851559428)) (node (lf 11216124826914795126824) (lf 9297942718657935556624) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 942187) (lf 9150593961442522431532) (lf 942187) (lf 942187)) (node (lf 909375) (lf 14965932080) (lf 909375) (lf 909375))) (node (node (lf 12013756563) (lf 783720904101576748) (lf 972875381952888868) (lf 12013756563)) (node (lf 516143) (lf 927836086473162776) (lf 516143) (lf 516143)) (node (lf 132506789404841) (lf 9150512904345811009594) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408159) (lf 1044950569250971730) (lf 3408159) (lf 3408159))) (node (node (lf 1286299) (lf 1080966176089964602) (lf 1098971775351783466) (lf 1286299)) (node (lf 113813078204559) (lf 6420241642551826022428) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 9298276037806919712880) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408207) (lf 909801896485978120) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 909804095912099852) (lf 9597689991)) (node (lf 102816082649227) (lf 927820693310210064) (lf 8707809066472044118084) (lf 102816082649227)) (node (lf 12691792317210438565912) (lf 9150593959243499175976) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130793) (lf 122606686879780) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 756694358065217564) (lf 8560199058696801173524) (lf 1171471)) (node (lf 7852040213) (lf 9664364560) (lf 7852040213) (lf 7852040213)) (node (lf 1990819) (lf 9297996778346138517550) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1004411581708681284) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 981879287706239020) (lf 127550328799268) (lf 85771907383428)) (node (lf 125357547602052) (lf 1135002771930857496) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 136353267253326) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 5460866824533992112136) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 16107044931) (lf 882803388063301680) (lf 1269911)) (node (lf 50033618231379) (lf 8855220867485170778140) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175186152) (lf 882780300131205128) (lf 16175186152) (lf 16175186152)) (node (lf 3539285) (lf 9002902895471056437256) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 891794094777729044) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 8264843985735028801552) (lf 1044953867785797712) (lf 59926672416781)) (node (lf 138003407855819) (lf 8855256905078282829868) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 127550328922148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 963859940924637212) (lf 765703198936973348) (lf 1187857)) (node (lf 1107986125593821334) (lf 9150566924451595370512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15638241477) (lf 8855446057362144362542) (lf 15638241477) (lf 15638241477)) (node (lf 3490059) (lf 945864779774967878) (lf 3490059) (lf 3490059))) (node (node (lf 963870385950048390) (lf 981891932828155950) (lf 91264834207782) (lf 963870385950048390)) (node (lf 58829979639883) (lf 16912449560) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 138553095848026) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359031) (lf 7231790284410349322248) (lf 3359031) (lf 3359031))) (node (node (lf 417827) (lf 1135020366734786638) (lf 1062958370958917680) (lf 417827)) (node (lf 8929206034056095482002) (lf 1080949679992766492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 666609717040283660) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 7969660049559096819724) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p35553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd441fe443d894610f221fc4a3087d12062508480a3230d348c8538986a24e229b8c20326e113862709396a5a3128c968530b840a4c2a2c0c2010b014f3627e8624a79716b42ef53c981aa4d2a9e3c12100ce08929e2c18727871fec393c8450e4d4f0611082270a420a8a84bc29f01ee03bc045473f8e7e0772848d09d2122425a9dfc4fd0a964ef626886248fcf20043f34783908a1e0a9ddc06703d146662d685da906f1e8441b5095a12a466292ec6cd053a07a28c8c06f0a4e0dea876c0f701e600b21adc34306b5434e87684030822103486950eda1da102c20390d4a1db43b4209925c87f70d441fd5091882210348485095a77642542099190a777102c2039090a77303bc96053b7832606c29dac0eb03d14ece36b849b27560f7c3f687ef10ba21443fb87e3269e072c21453b189f6153a9d7c6d708aa4e849d6c1ef1007200c0d8873b8f2e1cea9d5c1990cf20f7c23a44b1892e12c21afc04906bd4ea628e854ea74f116422a844b17294e962d485a709c54e8e3fd8843908a210a9d0c49703de12b29cfc51d0a95468e86d9265080a49821fdc60307f5466684e91a3081246629cece5d1e92102477b539ba3ea42f4204921887f7050c1fd48a39272236403c88a2a7332df403c8ae8a72f134c0108226a72b018c045475f8f2a1d7a6d6cb991b5a0f7c6d8539382720ff29c8c0190042022a9c7d38727154e36251849f08d54e2e0318226a713128425183f6a70f149429086cca70b0d4409c83faa7070d441fd53818a16015c9bfc53701024df640c86f78fea1bda9bdc04701214de61a6851b06ed4dde900920b075e484a831d05d20c60ebc836524da49a494c1d7925aa6eb080428e8222a6e7038414a42eb8a2217ac17584c3042a1bb440553718ada02cc134536f8d9e184c3485361a6c24d9a9b6c4eb0a6d095e0fe809b04ad4dae15093698b6a16c42714461883611821abc34306ad4d9e0fe809b04b9302e65f8b03017a302a9b2c45308a2360a9b1c4eb06b54d0e2ac81fd01364d0c12e93618eb61c029afc6d10d211ba61a3855b0dd24d6a9aec03d06b94d6e0fe80a304b90d76278835c8f431fd43d053598a021a9431253578d4e189a9aac7a30e431e543905353899e134434452a98a4e4aa29a8c15903614d3e22a84aca69b168c19f82b301c20a4a414c84f10a220a29a5c0ef023d4d262d185790ba14d1e24b86d907a612ba9a2c34309e20d629a1c09b25e14d063ad8748a67f13ec8a6533d9fae170c7dd533b869a1294251837aa673197c36653378146096a934d33709ee13cc9345337a29a13bc8a75335847208cc8825333a24e08bc8bc533182860ffa178c33d05e14cbe378879aa65b00dc1ac532b869a01a407d837aa6530bd49544d8d87e636323b1c85d0ec54c9e83d822f21194c9624b84af035e4c8e3fc932190a21cca0b3c45b02cd4c7e0778120a63b44b48bf822f1f8108961008224a5530804954531b89fa19942a55319832a11da98bc5a30562174a98ac5a3041a0a521e3c4a501f60f1a3ffc8010ffd4c4e025813300594c4633c819906254c3e34285a70d994c3625086870d994c2e301814305a54c26077811aa5d3130c9748582a60f144c02e836ca60b08bc981d297260301fc97fc74b0de3212c37852fd8b5a177297dc04b25f307040ae52f7903e1d3297ac7e110ba1c8a979c23d252d4bc6018810b01814bbe36e8798a5db08ec1379296a5d7130c974c81d10922012973c5bf0afd4b9614092e38b7a4b862ab857ea5bf018402f92dd863a07a296dc3590b064b663ce881f9072207a3d8c7b110921e6296bc01b00260232104c03d03fa09d427c8208a5ab13d4020841306b94b4e2eb86cca5a3191c0be8440a59f07bc0ee84ad0e7a21743fb471f904a1c7a966c1dd0fde214439f52cb8f62212438052c982da18bc0c592c78cae4b163958801108d4b0e2d585dca58316b41524167867a05ac31882f30cae1dfc42e883e82c3059c00a81608cbb197413e827b1ee519767b0827f1f3d025605580dc8127025400880928967127c25945858cba1b322c0c51d04860bec0358226896f161425b8580a57f04cc0ae41358aae160a099c135026607a21e3c5b7078d4ae625285b707954a661029298800f001c00192b8a57b05e40f44759894a0f1a376c6ed0eb11eb63fa87ac8f4b21243d846dd8dba1e92002c00500021434109475b90921d6a3d3c7a70f654aee00280030ab2096a3ebc0dd00460572372c6e50fad205600380010a160daa370c6e110291e9e37087a6a573155c1c446e987121ba43ae52b78b061ee63d8884910391ba637487b88ea721243a952b586960d7a959c50d0a6d4ac609c8164a55f187422f8656a55b1ff4388c82f0e2105e60bb817b005905d60bc817500594aae2ee84fb0bbd4aa60378226a54f1e2442e884ca54b04dc169462d810e022401646278c5a132431352a3a066409c14091bca06709f413d826f20654a86805913504f2444a94fd169226209fc80a529da2e244dc13f901aa5370a0413e90469733115c22a844917314a6609b85f905a54a5e0fc8208a52b4a548f385c724814a562e185bd23c936de033806b03d136b66d68455089636aa6d6cdb7089236b2949c04b02c94a461a1840f06ad3d7e9488f5f006200d47fa4f5fa5223ddc01d8f5ea52300cc01c803f1ec1) (ReplayFast.packedGroup 6 0x514e3f787bea8a312c4a27d3c3031950fe2d180e10f8a1ef438a876d104e50faa26c5a301c21fdc3fe87630e2220b4a1fd34d287e044aa25c7091045512607d92c0a88f18fc36654458b4a0ee2a21c5fd0d9951062d28292a87f09e42e8543d8dc21d2aa1dc7ff096150e6032808ca86f15ac13554358da612ba98bc7fd105a1c443fb8763057603842d19317106a08dc08a54338cea0c52a18c56304c940b628292b48c6f09ec81644c38c6e130aa17c24d062950b625893c3031550ae36c93c1268d509605e9424a8530a7c15285b104d11c3e393870ea84f1d443d15425857203841268113269a508e3b1870a81a302240688122a84303a41dd53f58d0e12020c8c1910361074e0f783d3057202f49a393f50ffa074c3888112a83f16542f053ef8b424fbaa0ed013205a09bc81f42cd8d020b32a0dc0ed02410b360d082cd0649506639a8727030d505e3f68730a82b4c8439f5413872a0eaaa08c69310b31cec42c540f83661cdc089540da6960ea497e540b80c60892a04c5ab01e24b0c08f83a10eb1501e13b9172a80b4f0425754038a3a0892a00c51b07854ffe2d083b8a7fb19cc23b53f583de4fd29f2c6751092168c12688270ec61e249f28292a7f720c42e946af82a206c22eac0d7023d173e2ea86af0b9d4fe60f784aea7ef03bc15153f5a68e4fce99181b2a7e303bc9ed53ef81c60ee29f6c71102294fae27e854ea7d3064c0d953e7a6421c929f2c1d306294f8e0229337011d4f860ca867307be11d29efc4af27bb1ffc41853db8b5a0a8a9ecc5b705454f5e2d28294a7ab14749c547378e221cda9e9c6e50f3d4f463398474905320a434953cf904a20329e0c693276720943fc53aba68e4e3e9568114a6e708dc899536386b24d3e3d0873c8ebf1d7c3a05349900e1fda9a1c7190fed045e03c80bd022d4cde02f806103d14cd6373873ca66713ec2a5532d83ba202a419c1130ba21c544195325a24e13d489b5319880e42b298ac82d0ba14c162d682a0a5db1e2418952db8286180c16a52cf80224b2600e8164a5231a442778692a347125c9674dad86864b6a433c2012781219631793b290c74e9c6d642eb83f60baa430c201271d217e0f7932490bb00d4982485b88a64b22428d0d32345213e99a933290971b5c9a748498da24d22422c2b1262920f624c93aa907709e49a14839806e4d8a374c0a30dd120d619f937286bb0d0c1ae482f86864cb2400c55b266d1fd624c93188fe313b49764293867e0a4a12cc1fd04b109760fe825c84b707f412d44af892e12ba1b3c34506cd0db61a2836c85e70cf4179421583f60852109c1fb042508460fd8210842f07ec10b4295867e0a521c4c34707110bbe19e82ee86230cec188435986860d623cbc04125210d561a1835487df0d241f74369868a0da21b5c34506d50fae1a483ea87db0d241f64473893211ca23bc49908ed0ee624e83b88e3b1e5c38e46ff8f2e1bfa3c9c7970f251e1e3cb87868efb1e5c3be476d8f2e1db2396c7970e591c563cb871483bb20040ee4131900204c2052c80101491f7640087dc8e73200439c47c390021f0a3cac8010fe11c4e40087128e572004395400f8f2a003a3a8c7950ea11c263ca87088df31e5437c46e78fea1b9a3e7c7f50f9d1c1e3fa87068fb31fd43ec482d905e20b23e0c82f0f811da641787688e8f21143a34717908a1c5a3bcc8450ef11f9642287e48dd72144375482590a2213a3f7c8510fdd1f6e42887da8f1721443c5477790a21dda403c85d100d1c6642e87188dfb217437e47ed90ba1fb23f0c85d0fc11ef642e87bc8f1321743c4477f90ba1dfa31bc8250c6d204641288348fd720943f5419b9072066a3e5c8390f951ed641c87b48ee720e43b9470590721c123f4c84b0fd11f2642587c88ee3212c3b8474390921d0a36dc8490db51f4e42487d28d83218c360480f90ce1b02406c85f0d81202e43286c090132184360480790b61b0231bc83b0c6d201641e86368a2b204428a4747901a14523a2c80f0a29130e40384c28e87201426147419016130a39ec809098507763a281dc8e5f1d0c0ee471d8e8e077238dc74103b91c6639e81dc83371cbc0cd41318e3604c238bc71902611bfe38e81308dfb1c5c09840a58dfe029237dc6fd01491bae37d80a4801f1bac00746e78dce003a371c6e3001d1b7e36f800e8db71b6c007473383de125c25787f910a21ccc0c981b1109e19d434887f710ba1e2416e8312861f0cec187431386760c4a18ac33b062911d624c84748853126c214442b893610aa1ddc49d07750e1e1a3838687170d1c1c54385868e0e12256c497095912a624b84a88957125c255435f86960d7a9c5c20127154e4e1a89392a67f13fc99f53298a4e4ca29a3c1f5268d4d6e2ad935aa663180c99852d586864b52988c33b26214c1e1a29306a72f13fc95a43cb894a0f2a131c20304c5099e101826684cb080c1324395869e0e52952c20525490f1625283c4878712941e143c9894a0f221fbc35107ed089e1008226844708041114229840208a2134c20304d10b3e10282ce85a7081416943ff86a20ffa1fcc35107f10886100822086f30d341bc444589461112221c4a308851106251844085af081416b42d1840a0b4216ac20505a909ae101826a86f70d341bd4377869a0dda1b9c34d06e50dd61a6837487fb)) (q (ReplayFast.packedGroup 6 0xd7aa85c0630441525e2d19496aa130cec33a8806aa0b5414a838d5b07a22b92a83c3d3079a2b72a82cae71aba0f3c6c0542780860d54a13929687eb13441bb83f4aa07080c10082a087eb0fd422254438c02510aa80c6750d2553fe0f681b2a9fb12b49d18658a9f7077c240544581d25112964c6730da607bc9649434a9f3015401b808129ef4cbc1ab535f8da64d7aa7ac0eb01da00b2a79c1930cea0c4aa2cc1f5079e5162a78c329285153be3c1878ca9db1e2c4064ff1a4423fc411c916ca9d713e41ad54e9a7661a52a73c7fb0ffa210c41686570d72172a0a0c14100594c4e0558203262553963188650a97752ec6c354e3879a2fe2a70c44708b6113c21e8b74a7e707bc0ca93f30959537e0b5863105e55376a6e828104fe44caa6ed04304fa405aa6dd16d244209ec83954d988a611646cc54d796f253569b28d70a98b53145be529fa99e30fa837d29f20de0a0413e9040a0df487413d906ea9a705f4222542d83e650b210fc673043d53460f9818aa99f113c2288b7ca99b18bc32954cb82d653020a0c141027a07a2a64c0490121531e22b8d6aa98b11545b954c38026006c04854c18dae07cc22d942c833b06740f454bf95d2361c1e88d5ea97b1a0434292ab09c5518613385af28c152ee1e68d5ea973035409154b78b6e03ec1e4483789ea0d6441b861c9a7f05cc69f54b5815652caa35d46b06b152ce2b18266a963099c05780ab023d52be6c194ad95d20f3c6af54ab8bf218a22a9c19526a1130e33c84c28aa315442628552a953038c0f683cf286a4ab695681128e5f1cbc089418183ea125c08a870b0e221c643fe818109614d0e02280dc820b125c228816d268612c2081c193067607b408281ad0206042438d87270309041639a87310e4e1c640828184a94f140431254a580aa08526a1c5b71a85528e14f81e305fd52862b58268a93f186c912549d836207440c2549b829e07ac0d854998ce61a4aa4bc2b30ba152563958784a9271e2c3925419a83206daa45d48b0361501616d8fca85d350141745491808e0232a46d337011951ce3e087fca80b50145838af706522b64a398a68a6230b2498854738cea186c368815506662ab42bc868f10a61de417182e50592081c5668301152d4dc60f99370a80b0ca4a024d9f82e6367aa02c48d280950ae1648d3aa80b1a2c31394050da20ccca3982b92856523498a8da51a9a34ac30d8155059247a4a4190bca91b1b44a3982b90d16189c18093151b4a317c30d8207226d520e09b82cea8f705f422154059b721b4ca025473997e32bc646861b0cea1a449d99346a8574c545d2541185760ae460f54059b7235445d48da703ea19d430d937188ae4d7e25692c9a7661a426cfc49b067618d41648d9185e235263c3880e843f1b4ca02421b854a086c10f83089a8703ec15244c3849a4d3426183149a7f18d41784d21878e4dc49ec4c0b8fee12ba174cbfb15d250ac1748d86942b011c964808c90671b440f68579017a20ca508c2b919351c3e38e87c48c671c3c0c2437d82e618d499641a3834607a2174cd3f05d20df4193935702c2120c5088d9f195e19cca08437da6be0c9c6058cbf207e15e41d4921085d334fc0f6868b0c4e51ec241837d05d205845088d9f0c6652348594633857618cca394a118c3605648754633942a28446c88c530c660c04690437d8cea19cc6a442e98d16189c0f694832426186c6a1819306fa0ba40d8948d829e2e42a41c68b0c4e07b4159947306fa520c67c54738d16189ca418d428c671684071849d0cea064c19d86d103da0b2498887910f121e2c3ca873903ba21344068477032206cc0b89473252218cc1bf838101764cd269fc68b1a7e189ca4683270906326ca0886731af9504605e85790da207b4a088693032a215c6cf873902b206daa08c6d103da15e405e9410a91f21640d9548da6be369430d8327181632fc8238579075248929afc2b9064e32fa69fc68b06720f440f68d3f28f6120c69d86751abe07b40c9837d05d24d446b542e98e621ce43c48857062a4d7c0fe861b19f228546cf849905d10df60c993d906fa092c6cf831526a2522e39c8790a8f736946a6861b02b2064c33a81b110b24d7a69fc68b0c4e0f44159810d291634fc66e8d4327b2186c0ac8161050a4012261c78b0ec90ba62d180e10cea0cec36887310e721d8c3c487ed0e32201c42b934d106a0c4c23a82e90a2251cc9488255084a130a1bec19327b20f1c125837d28f5522e36881ed021a170ca44c1930cea5046a0881b2a90b1c9c38d5477a82a06c2a15d477290a303c5418327179e4c562bc82b907a61b4c9a3942b0ffa1ad498a5485a90a2ba2a43c4eb06b15216a3b8d8703a60f4c34583270c4e32bca41c61b02b20584875548180960252a3fc8590d2151f602580dca8ef51dc5fd538f80f24e3aa3bcae928ee361aa3dc3150fea1e543c854778da60f4ca3b54798da651de3998d3aa8eb149c0378378a7b303ec9ec54738c1e19bc9af5471813a00f41ac946f818251b638487a28323052c0c8546b8a6e51a6370879aa8cf011c99b802ca8cb4ecc256546383c20482a30c56d0eb14f9e2918378835f4f9c0d7544f83de115c0a8944f2741517e99081b2a8bb04dc0b1545b8fde1fe2a2cc0e30225515e0718832a8ab16ac2ef5433832650ca397c7110e5d) (q (ReplayFast.packedGroup 6 0x58062b1859ca9b308ec71c4f598dc214c27a5c2811c5d3d0617a92989ddf210c4044e55893e128c6f9cd71079a35ca5d0c45b29b1039e72a8f411dde14145d08e551e823bbc28280e71eb23d2c0c1835f1be53d667838e549e833954af58f411eb210047838f4aabff0174289836aa67717c41f74f5981ce127c25184691ac6359c2288f4a9d03128c25083f927120074268933a9cab3d647408e552bfb07140b05477832a51daaf6c16d03e6114436992b3a78a12b2797c06526753c1e333938c9b93128c25295dc9743543c72a4b9d894212945c5c0b30ada0e525c3c6a709252e062fc82d4962b52ec6c1486380360372073c0e71e96107624f84a308d1039e43195ed01ce4acc58a867310c6181c24f8dc90d96079c2518495094a106c20e8f0723220f7c5c68b810da61a4442688070b4a0a945aa4b15893e12845ce84491715218e22386c92c0219ac72a88632bd23d02073d5fd0d9612945d08e5501ce124479785d9170e57fc0ac8b14abff127c5bc83cd16f52e1e24f84a5171a2e041e68b8e81cf57f4797849f174e12945c386cb079a17645d540e581ca039c36d4ba1a5661284af48f412c062e841ef8b9290c74acc24f84a3094211ac7a588632bfd580e2488160ac033d64959849f0d923d2c33584112bff2e442278b8cabfb1aa479783a903ce127c2528b87174e0f3c08f8a6a9d030b7c74055fb89461284af355f989461284252837306ea133c00d8394abef08bca7c55f5974e184c5d2544181d251029aad35502b557c622f87e98fd21e6aaf6d5eb1e81579636c83d3268e578e9ee85d2abbf19e4a769310a567128c5ba4e258062042413d955701093826325849f0946116ca6a41e5894612942b78e2509d6578c71095ed2be25794af992b30c96193caef835b0f321e8c3a987511c0a4a5c70481e51b96383470b91911c0e5294a2bc2e7061138363d186f928ad07960f286c9008e0c2470682ff2bdf018c0484e0d8a0252aa704c7a30ea2381494b826d0f361b8471285010ade57d41208e0d1c0e1fc42868e090a6a158c35295eeabeb1e8c3a88e05252e1be4712864f094612946e582492322385ca2bd4572ad94aceaf18e212bda57ccaf28e2509d64acaaf9c4012bd2387aaf2d5e51c4957c6af18e211c4a38ac206864d09d65794959d2b310321e84aef835aabdb3804af68e2b05be3812af6ce011c4a578c710840f2bda192c02084eb06b61e6c37095e5256557be2dd859cabdb38049ac85f91c1e0b6470255e989461284af455e3abc63892af5c5f7271157a609c83f8abcf0d4499855e3abc65796702823b1c19569629a95a500fd578eaef84eb06b21e6c37092b3093e128c325846ea8af1e6c37087a30df21e6436e850b2b2a56f402b853500fe168415c81f128ad578670b91911c0d577e0218e04abbb01941ba52b389d6128c25295191c2e46449598e06abb713ac11d9426abb31b4c34a559f8aae13c4acf55d7892e184442593a30ca5538ea718beea8d351a429a555d847e5572aeac05d0425574e28e95baaba3043406055cf85ce08426c8c6311b213e463c583129efb3df416d82dd1eed3df67be82df1f2157361f7800b06d94bae9759548ab97099c2678224ab23139cac895c9a87a4a5aae3c23f226d571634584b6ab870274060409981321b6aae0c4710c7a11a2adfc31705a90e2604e8388ab7b142c02b836a8713155c1c455898a1656229b3c55904f24d9aaddc2f5044d529628694a48e831bb43a055b98a1614daadbc2f505a5534e32394d2a56f02742ab92b707113d9e01d80351ecd1d5610982c10ee61d52adac22d252d56ce23c9392ab63010ca7555af8cce4d5aad6c8430f1956aeaaa880aab531a8c280862aab4f060c04055a58566084aad1c5590b0554862809520ab43199c3135599ab3220842c1559f86b64b642bf559d86b6566e9e983eeab331e8496a559785024a5aacac50b00ae14d403f83d106d5564e97b857eab13015cac455918a16563e2de8534ab1b01fc9be8534ab17171c29a5589875e0daa40ac1212a091e9e1d780070f4e2052ac3c50b0a6904d6062944b02695616031949095df177c08f85c7021a2bbaac1c7a7071156063ae87072a6555fe0848a5caafb198c2a4557b806e0d6c997807eaa4f549c94b55798f5a1cf2abbc55b0ebe4d6aaa7c2652a9e098a38dc7830e3555d60e2815e8a671b84299557382da5334ab8d2c5030d55be23c83f6aadb015c040556b89ae1892ab4c2d1059e1344ab3c01d0451559604d80c0aac71b8429a55618e9e1e84417555f8ada02cc135555d8b7e14d2aadc55b071150eea1d8784aab31b943d55557a5fe4a5aaaac49d01d20772aa9c64d16f91f663ec874eaaa3149c0378228aa9f133caa6c01b0451552e2858366aa9316f42bf5547885a551603283788717028c2ad838aaa87027406255418e56061aa9fc5f70c4554f60a1860305ad54ee0279396aa7354b4060553789ce4b9aa9ac5f905a154ce04d80c4aa63070c0b0552f8046058aa96c7050e9954ae027902caa5313f431455278e9e1e841ac5525808e5442a91c6a30c4d54862fb86a30c55547e0558262aa3b1d2c370874d103e13b413e85bf0afe12e4299551b8a16015c1b655198a164db29c2c42d2709545e28d8378aa2b17c4a89c12f07dd544609c8162aa1f013c95a550d8a0a) (ReplayFast.packedGroup 6 0xd44998959f2bd20b645ce55f999723a4aaf0c52b023a53645ce84a3094a57a478095f92322584cb0d95e11dbd586e295811d29b22e74af48f01094a128cafc91912b16584eb058407074a3b7aafcc52b173a57a478095f92c16100c20e8f02abf314ac5ce95e91e020474a6c804b205a3a3caf0c4012c4d3abe00892b495df14ac7578aef170e2e72577cdc91d2239bc0318aef09a2079c16c959f05ea0904ae8c2d12aa70c5c4335549838251f2757cdc91cde582c16f8e9115de13442958b9d05b6567c17a92a495df2bbcb11959e95df3cbc73782d91d2214ac75744bd8a561424286850b097a37947978e9115de3abeb068b9c95df143428584bd1bca14247488aef05b2586cacf44bd897a08f457744bd8a12143428595f90a1a142c25e959f2c4a578425a84a3094a14ac8c88aef05b20b6c08e8b9d2a92582ca6c8eaf2b16554cb09558b809640b2aa9d42704fa3ae294cc01d05a512f6b1284470a161434364852b097a060c94c960b0cd6554a94cc5f90a1a142c284958b0c3b1b2c0f38e9105ea0b4c168801d062e0a8c11444bd8a161434284852b173a552425e960b25320bd4afc44bd8a562bbc01a8eaf0a1a142c08e94d92c4a578425e864d0c3a20e4ae8461d896a12ec3d1879f0f361d4440886e10c3a4a5ab12c50b0a1a14acb14960b2c4a04745ce94d915de012c16d8ee72b3d5896285850d2c525894b05559f89461294acf56298a161434b13cf071e05589616f8aeeac473724748961b8482018cadd55f9ab163a42af0c50b0a1a57e4b0595eb2bc23c042009612abf3142c286852b0806104478095e917395786285850d0a5657ac7808405023a0e94a6c55d1874a584aacfcecf23223a32780c4a3094a3a648c88f009bcb128c2528de523223752ac5c4a3094a0dcaaa4c1e51d7e039c286850b15de582caa482db1d195526073850b094612948c882db1d9d536625184a52bc1521e120938aa5f308c411e8dd483cb2e7409b8f33173a04740f28e13009e058a577c4a3094a2bba975c0ab04cd4b9e11d823d1bb53cce0258ee7826e4be275fcb9d0a02047475f83a92a1e384a75fc11d0752079271cc1e51c25380603194c8973b04740738e012c3638bc2768b9d1cb20e9c720804306b21e6c3708e391c993a8e17a82d09c7338e4730c4ed0476562a72ac04306b132e625084a5015a0e525cece2f023a38040738b9d074a39025cec4ed00860d643d1875129b24a5c13e8e3895eb0474365849f094612842528d7517e6355c6b78d710dae065442f85d91ca9047608e8b9d15ea32e41cc8ebf1d46398275fc03d1cd53a8e73a839901ce39aca4387a30e123a8cab282711cc93a8e0868e64997332e457a811d01ce2e74730855904f2139c1cb8e6b007a0d643ce881f2a9239d26d4c6171b5132e67428af5823a039c7738ea315ea396465c8eaf89461294286850b271932e65ce8eaf007632e46fb959f047a4bcc3a786f700fe042c7994cb9894a13b45ce8eaf0076127c65c92970e9e1d2c38386e12aca14d407f85bb2c4532e6118960d1d392bd657a8cb91c71217602a885c99733a8c08e8b9d1dce3abc57a80e7016e1b2c2ed828d197257a47604cb983f213b465c95f91d7132e62ac850b1d7e0d2425184a10b7a4bac65a83e519713a8e08e8b9d15ea3a8a757c28104ea3aba773caf5023a2e7477382751d453b9e01d80e709da4b9c3d183591dcd4b9e250811d094a15841ca8023012e004c57a803b0e1203140d5815d1c713b9e08e83991d6a2bd601d80e709da047425084a504f657fc3a787070f422bd42b08399072a0d6404b95d11dcd2bd607395ff0e9a207c13d84ed023a2e7457a8e3525ce3962b11d5051e654b9e2ac92e695eb1b2c2ed80e72bd20e5caff874f0f4200ec276835915ea3ba2affc03b09da09ec11d929695eb3ad405b81e71dce047c2e3810d0946128457a4f4b875e57fa08ec11d038a3d2a30ec61d0af214ea7accf590f3558862738f392c164b8c1d7961f903a1e941c44afd9b9239ba57acaf515fa0f7c57d52f389da4bcab0ec4ed252d567e25184a500ae01549c6cf0b23223a725c3c1c5093e12845c34f4b82c20472740c56304d12bbe286850b07d3397c8c88e6e87c751b41ac411d9c92047472683af1c9a02dc07386cb03ce12945778e38823b39240738e45023a0f8c72083e9074639621f4c4a5094646447198dc91b9e015411b80311d02393c0fd809d068e586c273855707d2204cac78e4c87d31b6c1f4874287c7392408e84a5094639148c88e3303f602741a380e72c3613ac01e83590f424e3472c85570e7a178c9c48e4f07c63d2a9c6c03d09d60d643d18709093e12849c68493035602fcb0f8e4ca71b13ac01e83590f361b84b0d84a509464644719961d0a6e192c3518e5d0c9a4e347284f4b9c92039c01e96211e96567ab10c5bf1c71587e0858dc91b9d58761188e2eac37128c252850d0a1638cc8c88e44823b02dc0f384a11c9a586c7228dc9023a373ab0dc4a1094a0ebc6ac5619802a4ad208ec11d02162b8ab0bc72303151c3e38783b8ab9b12fc25c95ccac2b004c1345541aa821deab09c4a3094a14342858e8f23223b7ab08c23f1d853c0e25184a51d364644781560f847a55b2b06c047048257bab05c4a3094a3a848c88f0eac13140c95a56078946358ab02c41d1dd5)))) (q (q (ReplayFast.packedGroup 6 0x2e642268db085c70b241714aef8bbe09242d482288b5f16bc27149d1856603841e992ad268d22fe07183d10b420eea327c0ab04d1068e25081a28c3b03c42ea45318b425792211c4050822103c5778ef6882b06540a643e183de06c21b0c1f5079e50d20a6c1ef036504be36b94cc823b0b7c16e8e6681cb07942958f0701ca04bc1b08e21023a053436584a50a560e5c1d18f191e9e17641f08f2a86c304bc07295eb03ca1b2c252852b06c2387c08e83970746053478a8f450bb23c9c1f0c3af0b7a363a1b0c0e50a0a543c29581e50836128c5ce814d1ac504be1d280e59e0e07941a284bd0a560f8427580e5023a2e7475f95e906c204bc7108e7d1e9e3cf476b81f9008617c49b185550aae32e478c412f86c214ac0728b9d2bd204741f084eb03ca10547078e1f1c0a57cc2f8812f0836010cace441586c214ac0728b9d2bd23afc1f0852b173a18740f28415068a58342118e671cf214c420d85f1025e1004acd44238a5613ac02183590f321e8c3cd87d30df21b84211864f2c1e37b46ee841b2a29193e3258b9d0896070c57a461d89d6079420a8345093e128c704960d084620643d0853100860d6c22b844d1ae114c66e98e79080220e2211c4eb097a5464298864f0b7e4b9c73243618a5603945ce8f41082903961f0842301ca22fcafd814d09d601041ad879b0dc21e7c3f581e506c21874afd849f0d92274245fc3e1029a13ac020835b0f361b8445f84bd05b23b4c7308eb0917f079407283e1029a13ac020835b0f321f4c45f8e6681cb3c1c07283f99dae0b6473e40e5882a0fe407249d1a9c22de230ed51908c2187245fc1292bd60b6473c841b2675108e1f0814d1e0e13ac020835b0f361b8421188bf13a12c9e421865293a312f429a8e7d04763b0a45fc4231e0e3b0c2e38f2a88470534211447385760452211c49f094610866b184511acd0396af580e503ca0f840a684eb00820d6c3cd86e10f461be43cc87d30dba127c2518423030637b420d812b084235c2211c6dd008213ac78381e51bde108caca8f2a88473c1cb08442183e60d8425e84950d9253840c184510a6237b46e0836707de16841e686d90bd217b44038c0a81cb3c1c0f283e1029a13ac020835b0f461be43908799082a127c25184a1094a2dd45bb8b7116f222fcaf580e5024a04ac0948ed506cb17e4adb40e586ca0d1424a815b01ca1b6c0f78195070210846e38def1e7a55b403e8423047e0f3c05c872e88431254210841b1b8a4b3423943e19e0e07942518eeb13a20f846f0818316ea106c577d5eb1dd10f864e883e11cd527467838eeb03ca14ac5ce8ebf2bd23ba420d8ef31dd61b2c24f84a30a563ad42ed85bf1b5e2e5c22b8d9a8fe317e431247dd85025642327ce85047a37da30ece7904763b0220ac52b082a3a6c30e811d173a381c72f804b1e0e3a8416d8ee71d19187620a8e9b0c3a3c1c750461d85be397a20ac1e50a561874747864f029a10546ea818316e5193e25184a5023a2e7470395e907363a64749841b1aae0ebc74b461d83ca12f429584eb0fba187408e8b9d1c0e397c0fc864f2bd23a62327c345083610041ad87990dba1f4cae687430be23ccc746461d8fba13ac0f28dc3068a12f424f84a3092a12940a6835b0f321e8c3cf86dd0fa61c843f58aef0c3a3a6420d83ef07da27446ab8d7106da17a433b80e500b61fc40ad84610c9e06540f781dd0e32202c3fb83b3095d187625184a106a24cc4af5861c95df128c250812b02523a64af38e8c8fe30794251852b1ac6111c24f86c908364d9474c95eb0cd51f760218e5e8c3b3a3416e8ea0882b01240a684470d9214ac816866b1ad63a843268e9a87f3018c12082f52b76134416882f503ce554a1f0c1e705be0b641f08ea11dba018c12082f52b761344ae843e185b254347478ecd048217e436581e700c60bd411082d107070c5c151414d829a0e0caf583e11dd210147838eea87c357ac20784092b5e3cf21c1c383029a0f8416f8ef687c30e0c0a6814709461284209939d06a24cc416c8edc870705341c18e6b08263a221c1c3832bd639e21c1c14d08121014b02414d829a1324282938907063a242058e78870707940a684c92712141428183a5072e0e0c20583e0829b0d7c0a643e19e4638ac7ae82812c410e0e2768e1f1e2a3c9c7a283af2c3e4b920a6c1e5094612841d283f9029a37b4202841d1bdd05360a38f5f072e0d4c0a68e79080a107473e414d80ae0d1425e81f909da08f40aa956d27021bbc37c864b0dba206cade836d0a6a112c31786d505be053432986db108e1f7420a83e10e860e0c9ab8f2287f358641fc43e98f5a1d3a0f2c1e507cb128c25283e883cb0f94b05861d15de379425e852b164e1fc416d82df03ca567a593c03509da557413e881b0ea24bca3f8c4a3094a4e321f2c3e50c3b128c2528eb923223a2a1f2c52b0d960f945778de5047a578475f85db0946129430e91911e1616fc6b4461d8a561b2c2ed82491d3a16fc62843e59e0e2bbc6f2823d2c263c041a484ed03f212f424f84a3094212942958f0303060b64acf85f90c3a464474582491c4a2cb45938b2f1656536422783e50a6e204c3a1855506fe57e230ecaef1bca00d411e84ed1d223ae430e82f51c4a133c16894d919720c2c18b8efb1d521fc4137934126b5584e25184a10a56) (ReplayFast.packedGroup 6 0xb24559832b157e15e43099170a67f588c27f84fd056e0ae427291470b8652fc99f8f9f22e2443c30b955ca28f3e648a391092c9f0154a6356118c2e055422c90f6aa83593c0aa95409b53277c5d18455171d277e22d84591b45276e0f982e88773184c6d442e98c623a5a0cdc3010141054e0f09611053d049e1748dbe81432b9c6c38d1716f6276c4ef8d5d1b120cf40b5863100e611646b440738c261b3c071849d03e2194c423883f0e561f0c0ee9509100e061c0c583b9024e0284339814f02a601cc0cd86e2833f069c0cf8338952b59bc54a82a9157559be15582b5185159b62db9668acd7299c1558b5aacd32b9c1558ce6accf345c5bd8d5d067a18c424e848b090636246b48d7b0d9e19ccb27877d8efa203ab32c2ff0611598e18c82d4acc3116c6c354c59d7e5312b2fd6311a2d59663bc8734ac6307ccb185637855634146688b5b19fe07d4b18c45b0c6205ac36b9658a65758c4b1b932aacbb2b9c15a8c44acb729ac22c8af8acb312c43fd96578e4e1e0c4219656ac7319d46cf532b8b6e1b2c1bd932b003658e2b2bce93030e0b7432956538b7e4962874d65321d136966058da4acab49fc2df9280ac6316dcb1856378b6e1b2c21a8e09003603dcb1b56538b8e170c87c50e9a1d216fc873565182aa185c87d85bf21f9593e0aa861705c959366cf8cb4ac9718c4391872b0efe211c17882c919160cac66296498d9e184c329564788b632f2b22d4c304cd3aa6365804501163aa484b5643a2ce08d488556418b0207a2b1fc06300c20bfab1ed01302123e62b1ac6d703e6116c25848638022218a59bcb37193158ce18b864ea2070b74881562785762a929a7c1bd01b92a6eb1382b105762a6a3ebc04b0fad2cde27286c50d96588c27e84ff2c66091c2a8830310c24d3a58ecb3705622c729a7ce25048e252c4a78c15167a0ac463685b701de5364b128013008a011ca1494f106562f0c64e814f210e3fd483f908920fa41dc2b892cd0a26183c9a75633ac4658cc18083072b9a13f4b1a958eac77542441f563980da58dea1492dd053d58d6550959b0b6e323c1e891630c2e3242b19d61f182a0ac498f8c6cac6338241b9801b01ee381ca14831d053d58be289805d056607c4109885b2c5b1d5c3d69306ac4b0244365801b266e5894a52562b8522304ab14c2fb044d589e54382b31825588eb1385c32c45589e8b685c722c1589618e9428ac4716fc8af56218b6e566ab0fcc1505762a82b0dc0572af558663cc86dd06d9573626384c52b99584e0198f92ac230c740589428ac1f295415d8b1cac171b2c16982d1063204ec0f4559bab362a82b02c0ab053d57e60a795f3a78a12c2af0c32b05a95046a088aacabaf185c65655978d96070495f558fab2e16dcac755d183c6046aae6d31f2b7b0484ad2c0f10b71567e9be807eab3b14349ae559b856631b2acbcaad056631d2ac7caad16923204652957702d6127419b832b179e554c646557785d2331aab9ccb10c2632ba3ebc1c10fad558601180dcaabb0154abd5555829e50660f59418aaa7053c081551d82aa2f1aa8cc7072b85538615d8a6ea9bb199c23854db82122a82063c6310cad030e06380030185531e01b94c6a9b301949bc54d7879e328aa63c07f297b4cbc41754b598420aec55754a581de0a7a2e5c7fd105a172a002c235000951ee14c85b8a8e7186c30b8cc6a8d7078408d54698b8e3262a28c06506ed00162868535102620643a987a1000a0d62a26c5b71c1150fe01e9427a8d20d629c4c50d27114e762868534a703131c2629380a5330bd494c95baa71b20fc3295389806e3b0402a87990f461e6c3a986f90dc256929c0c299044a006c1335371846a44229b2cc6d26c70ac464c535d89d651aa9a0c3472aed4cee2299572a66307cca2852f38d8a52f2082c1f30209086e07b821aa5cf0ae4a1f52e58572513208bc1ed022d36b62788dac8fbb00ec3ee52e389ce563a966c03d06b13a5e3678e96a55b139caae519184765472864c4f12ac1430e27c9426a1835374a6d502d8da64dc2432c44f10c93b9e77d8ee69d6310347584af5a74e2bd24e8c1f513a13dbe01d95969ecf00f41ad4f5d89ce4b8a7a0c33f2aa93afe22d94c69097125c4254849855a2122422c33f1089059e36b81669cab13e472a427984f23afa795c03525e53c9e11b94a49e33010c7b34f1583de50d2783c34326b920e61a18838900307f44004289851252d2781c1e1023d3c06086810f1ec13bee15782ab12293b9e44082a911053b06275882e9d7f026c2ac825a9d73103c1ad4eb189ea0d6a754c0ab050a017c03192df1d4350a41314e9d808e058a74dc64728f53a6628b85190d993a5e22a95d69d2718c41784e918156029c1514e8f895e51cc1dd4e8da66e3a2e024808c9d0b1b1c362860527490fd600e817707e938ae2b283949c4b091c0494e098a3e0dda703c6c7094605ec2218e0580d207a26e3cdc71bcb3794085810f208137967b7810d1f89371e9068dc59fca04248334dc38a1a084a6e0cdc105b20b7c91d4dc1a1d60b6c8614daf9b5e0b6c16c90dc9b5f430416f922e9b1f363c92182df2191363e16d82d921f532e6a2182d49197129407881e89193232446584e29817192ca6b412f889e04ba600c497093636c25cccb1b02aa3002596c1f103e62c0a57acb99174a)) (q (ReplayFast.packedGroup 6 0x4a5a0a6ca9f000a053413e826f211608b411c86e92d0a131c26292eb281645d2845d08b18893e1e06481bd1f0d424692082d921f1422e0a682ad153e575c6114f7d832a523ca4c46e99f6e4e047d6414d829a12ccad783a52aee141a0a6ca9f000a3054116823b2cce32f437495d7098e13142dc80f1066e2f3405b832b1916064c0a693210ff207bc36580d3195a4afcae681591096502c84c8cc30d4e0e9433490908dd3599c0028c15045a2a7c65e8cc50da63df45e6960f06720c2c26384c50b7203c41d692eb01a65734a058b472b2e053c845839f0dd2424a7bec4cb098e13142cf83290192033c0de8c8b1f0e19d42dc88cb02ea05e4b268c7e993f3df47c482d91fa92cfe1e68b3f289e327a9cad3951f09599e60a82b118da583e54f95d781a65894ae64f8781de3e1ca7855778cd21542a5ac159036906de39a81b5836a07240db47358c261b4439a87391086215c9b786950d66599a754c03f252d2a7e0028a9f1d5208b4a5a827d206609ec9c09022a96b3264a5a8ea8a9c3184c78a93a30ca152d615b961ea72b0b647e9418d8cb2211c3958189831a072c0c44ea99d52491c60e827d04f62ef4598814f02c2400a9c4c159275d46b680085bf200544860c993aea13707b478a93230ff61fe40848727264252727d7c1d103613aa626484c70652491c60e827d206609ec134802305aa413416c81c52005314613e903304f6314418b907505b64132628c4c9098e09f4819827b04d241d401182db05aa413254fc00515361f5c628823b045a08e454f84fd2136081c7d78bcd1d5244845a3509b89fa08e4116823b0fae0adc84d8c731d52583c890c14f1f09426e27e8faf898a06f47c38ea91f553e1e36286cb0d8e4cfc92e4a9f98a208e4116823b15361f5c54f82071f0e2f347d78cc32bae3aa45a3814f1f113ebe55581ed060631fc7548b4702d6053c0c28f890e460b6c3bf82ee9f0f1f5c26486cb066e06f47d795772bae4f8c7c34faf837a0ca418182d11d523df47c34a9f98a208e4116823b1536132415b82bb1f5e31cc54f82b7282231cc3eb85b71d52583ca70814f09163e2430994b4953f1f5c54f8ea92c1e053c7c48f851ef23df418c91209f5f2a6c19b8329037a52d454f94110c263e1c02293950aa246b27c3cff322423eba54fca9f0fae0c0c54e82d11d520b247be8fd498a31f5cb4c84fd0a0a491c60e827d04de31445de8a9b09ca3aa4598814f21f243647c390a727124e0484d4c51898e0ca43278c51214d5a663eb84c7248e307413e826f23bb5a6416f82d923ba58cc9225699a1fa429c16d864f062e432a991cf15264606dab33c5bf0ca1538663982b70576583ca088aa91546053c36a845b079a4cc2923d66718293f5e923918f1fae015c289821298e731cc15b94e098e729b415c8bae95372a5454d8c1d15560abc63956978da61ccab4ac37701ee0a7aa26d62900de5132b49c00106b15a26289805d2c5a084ab38c1a10c59341668282ab160d406654b82b918c52cde538814f14ad15160358226800b15140028b372b4a3892804d00920312cde2a28005008a091c26384c50126024408c962500ca5a242dc4005800a2cdcad2c4c7098a4d2cad2811eac6f01746e14b37ace21514002808904822cdc26381192c460c1cb1b92eb227612ccb3d9674ad230b7483c5637816e132c26386cb02a652940f4864f015605a40bc832916f635cc6c384532c6d44eead783a50a0d41fe8aa907f05ba44eab47cd0705562c229a7c0a9269d00162a29671000a2cdab46c64f012b0ca404a4e8da5b60bfa002d62304821394a4690c12cd25234365828f02a63a34002548da5ae01149a786cb008a5232b45cb252d0f053c5da4ea9808a4e547544a95952a0ae415682b7151159c62a29671098e1314b4385b901e2047c022809100ca5a261cf83c4ad0f5a149a5562581de5892b42c0ef008a5896af79624ace3024c2a2534386524d0a002d67104fe403c0029006ace34534002910eab7b458413f90128a8b131c26285452ce256f2b41c0f102415a06b2f8d80acff33946748b512c62332ab3ed679188a0aa46735679855a0adc6115677834e0c92b38d31f0a8958de5fc955516f558a603782249f173e2c11a8f9ca67f01acb144545966e59c42a29676a2431b1436586c70b024972780cf9b0466442a2a2d121267e59e42a283010966131cb3e8f012c6d59f62db950522ba59ee5bd89df93be361ab38cb372ce259de8908ae6ace32cdc2639679049259dc26396710491028624580a0acef043c78082992ced59e615a912118893146598815518a159d68b48273223959be8b385bf22d159b60a79082a28f16dc55a5121acda0adc15682b9267e1394b1184ff04862ad425985b72a0a451a80cd12104e24062b36c2b72ccf0ae4545560581e6581299fd33f098e59bc27e86690aa20c04b3a966d2ccd3c06780810f25d659de7cf8f8d84e63e32b33c59f297e599ca825675a2c255748b1827f2026193c1958d890c26361ab37d33f0992131cb3782492ce259d4b34500984fe09cc804567584920c0414e8ae72c163c0408795af0fae59ce7be8fa0ace34584aae827f05324bac809566fa67e5972aaed16104e6446a99fd6230cd213f429582ad0572111c2a8824306024cfc2db8abd1562295c36a816b0c62195c41f877f1d26) (q (ReplayFast.packedGroup 6 0x416e07890578752047a42fc1d110bd3f9e7f3823f04763e62829c16b1d25412603f86df8de21b7a7f3d15f04723f9a5cfcb1927e62e7a811c6d7029906be0b5814f035d3eb6317842a9f032094420414d83e605327b9c6d909613dc60b581869b5f363c8424d9b9b5e41fa0d7c1eb035e061a13cd0a904de42220a6d4df08b650ea050c17b0451001626684cb09921b2c002814d01423eb413e827b04f23dc404380891ee603bc18082470482582ca528b7b16c2366c82682c905b22d9c8018329257d366e7c082d9252a48e254fc15303d10b0e2288d9a84f313340028fad04f609bc13e80a101fe053411584c504f23dcc14785b705861dbc3a9931f048251448249023153e416a824c241294a0c1c07784c720a2193c1958627098e477280fc0571fbb567cac34f73899a00147d6826f04fa02840a684c9098e13142dc80f11ee20c04b0595a50112131c26285b901e24bacacb91c305b2429a13cc4cd029a0c1c80f8fad055a1334002827b04de09f4050814d0456132426286cb06023f7413c85b701de582ca4c8087048251440a981e91ee6408c826905b153e1d5c3d682d9260e400c20c813302fd3dce1208089099a132cb028f7302f211bca6a92810b8e4a2a13ccfad099a001413d826f04fa131c824827925d64752828c04b2b2d407e266814d060e13340028fad04f609f4050814d09961324365901f06024144077960b20a60924a528153010e02240f4816920ae533c22d8d191aea05e4b02825f2856413282bc07101de16dc36c942d29a2171c1e694bb0e564d2c68888471f020b7ca72505384de09f41209498a0a313340a680051f5a407c18084a7055a09ec137827d098e59fc824c5c704f24bac8ed501f899a02840a68fdd848e57327edc45708b632ba7ebd485030d3eb67d68c989f6b04fc0f44fad899a05347b88b3d00e20c1c1808c9b18f21b54318816b1f5a325c78c845b29a2171c9634fad899a02840a68f71048e3dca7c0c6cb262643a27b9d5a5227612ca7b8c4cd2b9a028278ccc97060e0c0459e8c9b2c6231e2628c0351e56015c980470f898e1314124829904ce0c04aa644c188b61b5c0b7c18b258a194a050c005029a0284263816f0b6e130413e903304f609941338329062e004c011904d02ba49020b7c005029a02840b784c7098a16e4387827d206609ec14c8c511e3241aa0cdc59f03353c6678c82470cb93c660878ae698a3408c26384c50b720a3c11584e521820924a28905b2c6e1d4c40995868e1f00140a680a1098332640b7c4c109fa31440b744c182de0ae4156827b206609f48a384c9098e131436585b905320a6c12481530602582c99b904d2702023213cd0730b8e41aa0b7c16f048e1394115816f09fe3c6494b874d0ee61d3c3d0874904f258842e184ff09fa08ac26384c50b720a3c15e84c102124cf47f492d52bfa3e02260c28f09fe13f48368f6d20a23ac483384ff20a213f483687d30ea608ac26484c50602090c80f8055042612ec289905726f20dcc00e8419085a0b4c8329049080e544a13cc16f048e05bc27f822b09ca3c6494b87490e9a1d4c3b982792c4208ac26384c50b720a3c15e8243265604247ee8a9f1f5909e67b9906b021e2a820b7c22b09ca05bc260870f00763dbc3a4874f0eb61d4c38385bf0b864b5c2638f710b6e099c8e9809b04f20acc0604f71898e13142dc9451051e49b413c91d305322a7c8cf470f8b7e170c83444c182de1314260807104562a8459e959b0b6e5144939824106020c1cac791ab0daa58ba260c4c12bfe1d243a985c702de08ac550959b056616dc3878049011a014c0318dc323411c3e262945104561394a938241249658dc8cb44c18456132427295270602414c282870e82df08ac272824902de170c2df8f710e921d343ad877320d2566c1478299057a09e40848fb482df05bcb1095d482df130428284e504563f6c94b87490492082c18084c90e1e167c5508c792b360acc08485b7249e05bc647470fa0ea0b6c16f904d254a46b2260d62109ca08ac7ed92970e9e1e8412484c7098a16e414c83591fad05c600e808c82df1d6c01d92970e9e1c1c19e849d03f2200404d82572a66424c12d819303da038c260870f02de05c436d4f71a52e3dbc01a8f709fb700d401d8f729faf472c8298fdb0212424a050c14d000a131ca468fd724b209bc13e96690b6e167c18083070142541425987d72b5e4772050cd871a2e2decb1880a11b014966a468fd71931493e7db82991f59253e4a78c8f154231e464e833d0c6205ac03951c7967a537c63c4fd7a4b209f4acd92590b7e170c13e822b09ca49d4a9384ff051e08ac27284c5267a00d494b87490eb61d4c92791c705324cac7eb524f90020e7c9275275851e08ac1248fe7053200d48e992970e921d6c40092750736549c92b5259a4b20ae4156826f156a132426383010fae575c12484fd23b9575e14c829d214e582c16c91c2a933092414c91d50b8e476a92cd59b045613942db949909fe4964aeacc8f07a22a8292cd52724b1526611584e5074a5264a93c0432a4d526692c85c724cd4aee2ac857f103a208c3ad875125764a5a54fc5132ba9053654f814d2b494e06023924185b2400a8bad08f05b6427287cc13f2cc51dc63b8874b252d42661e68c1aa12700ec3749564a11700ec06186e9aa5a) (ReplayFast.packedGroup 6 0x111c8ea96a505525a7c29584fd0bae15042a18b332d3218445944b278c622c9ab52d1d5000a16b4a7e84b3088e210426395af2d3e14ac2eb85412d4a2d72b4cd6992d455a9e33981952d371a4442c81b0ad3309f4b4d51d5800a467c00294fd096656bc42085ad098e5a7c29585d70a864754b53827d04e65a6430d8cf90552314ab53c54319d20aa424681612386314c30d90fcac97592c42651d5ab5e111cb525161a3aa09bc8b056a5ad4a09f413986132d335a6494e56a58c265a8e3678f810cb14f1eafe93c70552314c30d9498a78f30ac9e38cf8a933055413c92eb293153f600295d729f95a8659782a916b153f600294fd108216b45a882a916495a7ea278004ad3b19d418854fd800a467c420800529fa5a7415495d718855a762d68ce4a9fb53f4b4e5465a8ca5402a7ec0051082575ca7e4aef824203b457754fd855200142c785e10a5607cc3698c4708b6184ca7e569d800a575c00285ad1082131c6118ce9040e163c30985e109fa45c4b4dd29d04e65a669759122ad0b053c5db54e98f060bc28ebc26f04fa475a936c6cb0d8e58a41bb82ff003a01a493653c7abfa055430d94e8908300144208c9b233f1504a274fab9f3608ec7f54c95847608b47d54841800a544c2f0852b278e12cc22386cf0906184c32c8841104a1a443398c94a21b44348cf53c7967a544c00285e10a56184c64b86cf08b607cca7e519fa2be08b48cf5371a8164f1a886c23b26e140ce11f8233047244327dbc26f1f6d40268199008ace707cc74b86110d6640b27c0cf810d294e36a84938caccf55c4329564d862e0992b25c6312a1158de18086530c622962b17d6311585588666782c919b1587e180967eac1f053c0aa8bd8abe71dfcaf955df8046007407e5597abbe565ab05c6cf1942322463e9605893a19d41648d9182d63642af9c78905de0a4418844aba78a12aaaefc0052baf150ca27c58f0bc1217e0f886d710be0424a27509b829e426a42fc14f08b61b5c42f95f2ab9b05443088278ab4b2ad41548a8aab2f00142d695972b4a0ad41548ab4ab4b565c002959b1515567e0be82feab3716b41558c22aa9b3054aa68aa0ab2f305455080050b5a55361578c6caa3b08e484255138b1e0012a83cc2d05562a62a74d0fb0476422263acaa9055e31c260fcc1f155a0abc63a54e594de0abc5df54df955e0abc63b50738dae184ca74414da6563172002c14d000a2dea58ecb1d056e0ab458f4005a9be0ab40a68b512a0e03bc264950729ca0c04b05800509f614048395507a9be0ae40a68a5ca9db05cc21454e9a9d23c52a72c14d29be0adc59254df829a2cf2a67d60528514cf699e8bbc98cb319415a8b08a997053c0aa8bfea933422413d9004a91b053ca8e54858c620cf42cf8329066e352c6dd82c90cea1b3c6a4cd491d25343e22d86d703e658c42588d0f1a621fe441286130cea1a3aa1dc33d2bbd4eb69d684ae95470f4c551542b9a0a330a97ad2f519794e06891827120354cf65e682b515014cae58082b519792a8e1e68aa2a62707cc0f88a92a033504415b9018a2830e841e24daf847e08e46d7513da10609bc852508198f658c46555073ab4a41446e0c70f0b8e363e6c78daf9b5e45048b7470f9b82458c84082dd2279066e64f9672829b05348398c992cd20534839870f000a4c4c18383010b6e12cc2cb8127088e15bc5738d17033636240f8810f02d6062c30986cf0e4a1cac41288470d1e1acc3295313a0e60534b2e8c98a603318c15a8b06a52b5134995470fa52a4c040a6907319321c3cb348307066e049c2db95052d011c3e0a69073193259a4002859720e64a5498084c9000a13ec0a683071932277c362812706724c4c124870f053a582c192818f15ce345c5fc80bd035d4c4e2db950509921b1436580710482054c99b808d002a0b4c192829b03d205a4a608d80a6030c0494a52f596020aac67f52c795020aac5ef5295a0e6053400284fb1536024c2db95051fce311292cccc318fe2f340b5964b03d64962807c271201d49b6b3181e8829b05349369275ac3e49ce15b9246a4db05344a795cd2d0a569292cc14f030d493e62382b71935492e03283c4a2830b7416f9140a3bb184c660494facf230541588c6c829b41cc0a683071421252e15682b915790536839814d00e200142cf86d523ba0c048e985b70966111c2cb924b0572252caea894ea497167c5618add15d618c424e86130ca6211c41f872b2a120624568814f065229da920c94b129d48e615682b915614776038830123a616dca8291dd0572325ca658c78a3bb2b0ca658ae4a3a7566c8e5c2ad05722ad2839c005098e13148394eef8ce63bba8e3c16b0daa532ca6885c71fa71cac42380c6829b0c0418395cd029a563c15c8ae8829b0534ae6800509f6092410583010daa3f4c15c8ac30c62537c259877f088e20fc32986130b2e2baa7e9c59f1542566c63c91c7129607c42db816b0f0a5754259872b088e061c4a7814f066e2f0a7cecf9d05b63f4a0a6d5cd000a13ec124820b060e0c040a68a1194222ba20a6c14d055a0ae455a8ae5158616dca839630829b1b545508c9718f20f4c0a651c3829e2e628d6c1552343185c13c4d339a222fbc6999197832606ba8a3d4ed062144ee97a818aa0ff45ac13d9070a0e7416c2dc906781de415a832c17707f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c9d04f83ad5a1b5c5e2814f2d825afc84096b9048e11c4550810f1f054206840885f2b2d5afe65696bf18fd5b066418cb12d7f05ac6494841908231ba60fc659183e31d49e28a9b253e0014b56858d2d7216a42a756b98b261782b56c6cf2d592f165e28b3cad5b07bc74653c389b216e295ec19326a1033e365811b019e06f406492bca56707cc22b815525653c669e184ac978b2f1432c8307129d35260ef8324978b326c78c86591a9213442dd84d70b722f14afcc0f1292b035408f4bc5978a122cb5c51dd829e0b240c394951d2543be0a796ae978b2f1425995af2bf12f165e2845b192d2f1632c8f1921de5ab4318816b0daa2f145e591dd2d7707ac0a79666ad5b2f1463e50ef8daa0c0487796ad03e65a9622d8e8c9fa7116c0f9816b0daa58c40a785c71fa6061a6a4cd4909165a940028625198e16ec6538d49195e186c0aa96a923a55a966a4848d1a92122c00286252bf300142dd8ca7291a0584a6a91d38b7643f42df96a4994f15742ce4bc5978a116c36a91d31906471cafc8071079a04840788ca6978b116c5e091c72c6201c41e6812101e22f128e9c45b03e61b547464d49a3a61964002859f2d760cdc194862305a23524b5eccbf195e331c646861b205b19d48164d498daa30ac6388c8918fa33048ee833f059219d40b586311db63522615cfdb03e630ac65896b5190530ae24b86132ce631ec6158c86ad775ae465f8caf179e1b647ed8802ad731b548e9948d2d6e3f6c0f996b9178e5ad45e056b98daa5abab5bccab179631f4842958ead6b05ac318966ead673f6cb588cb110062f42b58c1f31d194e8e2b392ea8cab4e8c32a56af83d612b43fd87f90e4e4c847d7cfaf030d3a363098e8d09595ab661082b118ed5aae4268690a7c3126c9f086730fde2032a45d4f30326522ab54c48d02c15a9687d92418a2e15228e9c6590602253a877cc1b056231c2401c1f3029e324c9d081d1100516be2d985ae9e3319648e943bb8d9e184432942f3908e20fc3e1877f07765a2417946598cb216b464c48e5a1de100486c46598cb20c1c00286591e324904472886101de047c259931f019622c4b4f846c91cb16b42da80050cb23c64920854910c203bc82b811f091a12cc98f80cb01a611b4b4f802b11ca25640af815121d15a7e2db86c726d20fd431655d59936554c59e558f82d618c40f5966ea4832cf42d686590602563c920955388b23242920c6590b6e167c64795d514222a84180849d167a31e40b59241066e0cac5e19553190910a642184290c0e5332b37c1550c2e599aafcc16b03e657e20bdc441087a05ec1bb564386a20d3421e55d7840a0d4430184e2ab2f2ab4b188a9c9e3316dc78c9573992e0f346474f199e3219629e2d0851fb62d0294ac8af1162138a927c96912d6138a4b1c96112c6138a89fc95712b2138a6d7cdaf03351f960228090885318d40b986c50d8e1f943c18428a0a30b7489f4c9388ae07cc0a893c5274106360aa818c967f08e48b3486184060804a5246ada0a2590a32cc5ad19322cfc32c80050b5a16c42da86c7182a153459e8951129a324494a84e302aa1ab4a72924f060631e43f088610cd611342fb843d19251f860b586c50d8e111c33384650312324c39186350fc153960aa852f0daa11640c6c61703194696a468b4102b22c3a59fc659000a16b42da8c150a9a2cf464c8c9719221b6422b8b3f02aa1ab49984fab82f2110a430c303000a16b42d886c50d961b1c33586ad0c3e3eac2ce88612cde414611d9050967f1b6407785b50b6e2cfa3f0c77f0fc210a2356c0ef0d592cfe1e6934b02423e1c0388b3f178910a62148d3f07ba0b1c302508588b211545a25051845a4692356c071047208fc9849051210919662d694e48cab19643568654aabb0c5c1675513998a0cdc5e654e5a4ea3262442c8851106138aa08d411198545868b0955ca9bf03f40f44b278ff6185c593477d8c621df28a3c2c9228d4e363bf8e92985718c49c64a97952e0ad41548abc952f30ac1558a9698ab185c3098c5498eb31d460d54d58c2e55caa4cc84d26dd4a7ea728bae9d1b1fec3fc8843104a194c359936e90832a941578c188b1b537c610400590820014acb95130b5616b426484c50b1a12cc2f085411d1916360029513293216342d694d516b20aa494f8b2ea9ab0014a8994990b5a17842638541165353145944841800a544ca4c858d108216b45af82a9253e2cd2a4cc58d16794a7e2a185e0a0cb110c832843ca33f02bc1334b2988e25a7a2c6c005233e0014acb8b29096616ac2d684c9098a575c2c685e11d1b11b42a193711d1947466c586171ad9448662a95fd0c2e5262594c005233e2ca400295970b5616b426484c7098a575c2c68337065617842a193711d1a4a7ca469120a33b467414891d0a53f11bc154969f253e5352aebcb2910820014aeb926cad3f475c975906eaceb525417854fd82aa2eda890cc9b1922325c5e19121190949b664e82a918914756b188d1a96530014acb91d5096613142d6969f0a864dc42a084fd108216ac264846d1d1a31dc6848b2918593a36363832b061205f49368e8d0889475600285ad10825a7c27e854123a9458613e9160a3af475cb3a51d588e233ac19b816119c258446744b2999f657f40aa82070c2e4222420c0050b5a131c42094fd0966) (ReplayFast.packedGroup 6 0x3e0e0b086271833422413e90fc95bb2b7460c8c650602073419483370daa16dc2cf848d1f0334dc6c28d151ab60cecb024c65800a16b419b8ca7065216c42da818d1f0e4c2480496152c4930666328c19039a3e025f3c14f02aa2f9a7c0c6d50916331668a8bf71ace18c40b581eb18eb1164b374c6f83d611640a886110b19319600285ad194e49040c681610c4e59446b68bf10af2184c0a790fc983307341808c6509163062632c0050b5a063465385ad24820adc0b0862718aa5944b4291d29833063415b8c4295bb06342db859f18ca0cdc1948c1906020ae463982b9158618c436a8add15d62b7c6378ad098cb31d40c68c6506561b5415c8c93142231ce22c8ade942305ac5088c7314ea29ec749861702aa1e043bb82e299270ae45614c65800a16b49208ca718ca0632641cf810ca5319615c81610c4e594453d814f18c931d60c682b70602491a639ca11059229d2637c49d2c760eea634c673279d319657c81610c4e15e430990fc942307ac0b58631029e59bc0c38ad30e460b249c641cd94222df450885ad16f628442db81cd18370f345b841cd800a284460d818d056e07345924429866e22a20e6d4c510c2230c9b4830116c21b5c07785b50d964c7c043948702a607a40e6817f16ea008c214942929e21fec1958b131e2a2dfa0e6cb610c6216dc5b886d7051e167c20c81cd0ca6185c5b94c1b8b5a28445bd8a11031a0ae452e4a11983616b46c38a111836319418086d90b5a16dca5d8d1902d64c7c03894c52859284660d8a1098cb063415b8c46983f0244022811e9837306c077845b0dae07cc365931f269601c402296250482054c0f481691e32534260dc5b70b5a306c60f8301094e5414b2f4c1f8b5a306cb2e818c983716dc2d684a72a0a063415c8c19060258ba60cd2730319304e13e826f214d2f4664981d102a24eba179c16b0c62595a0e6c8470ffe12c40e681cb05e52f3e1018201040a528a49fcc7326791f8680c93008ef3319415b82b915310b960f986d308ae12b43fc88250ff61de40aa861b2bb209f417246599c12575c222425788ae2cf20c6c18d060e095a177c5f90c56138c01595e084af2cf41778bd11f0616a40c686590606088c49f8257031a325c6488c790966055433490330fc1095e0c68bd11f060bbc32c8c1b1832304c25981552b5e57f433482570bc2186c3548c20927f06347c185a90b4e1964002913f12c624fc0aa84b32b5e57f433482570bc2186c3548bce979325444a684e285df2cf45e482ef17a12f2622b8c9085df063432c8f830b5231a411181f30b4e324460a8c1f0cd21994a588bc918f205ac0aa81870e461dfc636820d22160b6c1774c1f9922178460f8c7902d6164c4a0926c98d30c0c0c64c1f8bc231bc634816b0b2631dc4a0c6d3256524fe4a0893f27492f4632c954c979b3e9c11c9108978b145c2a64bc1803e0dda5a5c2391f5106360c68b3c96930ea42f0418d831a326a442c1950e311cb60b582e3059257cc3ba42578cb2169ca5885a921520a44396909d0602521c1218aee831b0634246825690b305542c6484189a2135c2dc47df8242091c82b85e08edf065433981b1082f21649b742c59c12111212bc18d09162f34aa985a90b4e2f1432c8161291a189ca6a8339082e0c2c07f94b121521cb411582c50ede1d6c9ad90e1073e4014091825704821f6e148909c8e5b4dc460f962b2139105ea6a8627291a2f34002841706021f6c5378bd1178207c439647db8d8a1b1c0f587df108232c4641816b030e1c8c392877f0fb63a4c1638b4b0c0921060f586cf0b1a31e23efc5a90b4e2f3c63a872d8d9e16360b586312ccd105e19c94d50c4e52345e686590d8a1b1c184929f108216340f586cf2676257444282cb0c0a0f7420b87df0e761cb47d748858b52169c32c8005110a2d249d24bcd831a122c5e28cad08b23f5c5e28cad198a18445e68c1d0cb22a6c0a886c50d9605843138c1f270e4dc27ebc30124b125761a8834d29a625727c1cbc519313bee3fd84ac831b2cf40c68c9a9a931b4c877418d831a325a660c1e3024132260b68fd6983f4224116909c831b2f140c68c1f08b61b5c0f98c89066e164c2f0852b18f22f0c0b580c7029e55c2644cc9d18fb116c36b96b098eb25144a193a49857078c08f4b0f8d8a1b1c1658d4905fd06365878659060200145e28c1f0b524dc42d394b108b6063419b8627175e11aca6a8bc9a3b245ac8d4822d2c552ebe2d485a70d8e05f417f95d708e211020c6c6c7000a2cec22d86d703e652340b096b3178e2ebc30b933b1792164c0be85e105fe14aca55818d0466427260fc45b0dae32b4b3988032a252f3e4b6896f09c52f2e238844296970f7420b4b499df624fa59dc45b16731b5c8774b0f961e0cdc1948b392d7a2d2259ccb0f06520cdc5938bc50cb2167c59c8cbd18e22d1463a8cc10b560cfc180960a96732ce452a8b4116962cec0fa86750c2e4d7a59cc6d718560c0442096730b192c3e5878b27964e2d247ed8cbe964f42149e28caa961f307c1808bc5161e330c5568b49197e2f3c64085ab03ea053c0b58ca5079e12aa587cc1f060219645878aa918e22d145e58c7d03e2038419f814f2d6e05ac35886cf030e3304391871903260cac6444b0f82c21b5c5938b0f178e2f040f996b4964f1b5c7c18b411672)) (q (ReplayFast.packedGroup 6 0xc04064818d05ca0ad455a42e5831a2a54acd8a88818f031c06488e706562cbc19b82e5031a2fdc4a7892f1a6d253e22c8d66925f09340a78976818f116c36b80c911ce24bc19582ef066e0b944a7830916762fac5f2816b0592414c3c2877f0e5620fca6880c700e214ac577497782c211c4852494f86562cbc19b818d05520c0459d8bb3049a53f45db81610c2e41e413c827d0d4a429a497c2ef0b56239c0c682e5055624bc576849d01d20cdc0c682ab14fe07ac1548a93067e0cac56a824d03260c04564816b059207743c8830e925f116c36b88e7066e063417282ab125e0cac4a78a1114e5253e155894f12ee2b12497c18d05560aa422d86d7066e0c048778a6c85df239c19b818d05ca0aa43ba832b05de31746048d4b060209340c98d290592414ca77830e85df116c36b81f3066e0aa449782ef1a2d25de0f986d708b60bba497c45b0dae0c048778bbc91cf309406482e511ce309c4978977065236142d5859f0d9e3e024bbcd850d9e3312497c5a9031a0aa400286c706023184496892f0c264e945eb8329165e30e41268c4f0c4e25da5ebcc610d9e184c19c8bbb059607ac0a7933b17ae315a613c18d05562b92612c8e7031a0b94154877501924bd462e83011a523094801849d2bf23652612c7751b76184c3678c0903d6053c4ef858c91cf2cec06488e7165e31f422d91d1156f0634313847123b209bc8b54977a246055413d8279038240d2473c32918fa2ff2179ca7305df0bcc77d42e585ca0cdc064818d05de2f740f5814f11ce333c0b5832b19b258840c98e930f0a1e0439c8777035a09ec17048e781920bbc172833717ba053c0c683010656309c597820719ea058430b907904f209cc352908685df0b9419b80c903e61b5c22d8b3b05de2f4c318816b2cde2f62177c2e5066e032459d877517be00142d485a7031a1b1c4bb830106562cbc5d8820711ce116c0f98bd902c2185c0aa954104f205a41778ab692ef0cdc4bb477ba0f209cc84342e581921dd41728c2518ca16ac2cf877b1a062f7467886cf0652127466c833b0cea30b466796211b2130b600280c90eea0b946128c650ef606341808c27040e340c30985a90c4e33d422c8cec8ef7032436b845b0ef630b4670477b81921dd41728c2518ca063400283010ef523a62d485a711d2239c19c84e329624dc4587477b8dae07cc2d4877b0c4e33dc67d81cd19fa4dc45d74cf788b616a4309820719db4dc45d7846b22d531960c6800517be329c1948b2f01aa4022612c0c9167633925ebc17d156f4dc417f497982d618c40f986132c62043c26049778602309242cc45b2d590b963ba80c90b3e0b945eb85ab12ee11644bc8ab91a06333c0f886cf0c2221624bcc4590dae30b24bbcab719ea25dc4bc8cfb199a33b422d833d0c6205ac1e7807297af33fc6838cf713b63342172c0c9031a2f5c180877b056a2ae41728abe8ef71dec6134c2594e20ad45d84bd7956e0ad41808c2497a31b5cb52494f8dae2f423bac0c9031a0ab4674894f0916253c0648775031a0ab46ae8c6506020cdc0c682ad1b622f745e991c72c6201c41e6812101e22f5a6d8c301031a0ab41958db119b2333cb108193035d36c6180818d055a3f4c6654d5d8192063415b82ad129e0cdc36a8c271762116c877494f819206341568ce901920634156894f08b23382597c56704c9253e59780c90daa00142dd8ca7031a0ab424684b32b5e253c1808d5d19f63354ac78be29abb15e430992850b8e5a8a597c0c9031a0ab45978c6588b63392597c6d5031a0ab415b8b2f184e340c1808ccf0c6205ac3098653107e1dfc178962106525aec5ee4b2f8eea063436a82ad056e1dec1808b2f185b07ccb3996b519a92cbe67d8ccd1a92471c5ec807129711dee612967318591dd68e5818c839b05b43178c74819307342d680c90eea2cbc3ba80c9039a1dec2468ba4965f12345d1477b831a0adc3ba8337065203240e685b70b3e123436a8b85165e57d45d38b6b093a0c042bc867516c6592c34747758b5a03243ba8b19039a2e8c5d48b8f0c2e0564245818d000a329c7c1477598ca0cac0c682b7019207342458ba5162e2cbc5c68b6b0602185c0ac819316c60b8c164877b0eea1ce43bf87891d260c3c0e582710359319606481611aba2c6c5c8815918c9357606480050b5a329c0b08d5d16e6367e0ac8b129abb189c00291d315bb184c8e8414d8326185c0ac82e32cb206b2064c1cd0b5a05340648db9091a16b40e6814d019236e424585ad181e053c002818d194e033e6df8da70c363e0a064c14d039a16b40c6800515ba0cdc6538d5d091a21840778329066e0adc2db859f0d8e317c51f8dbd1a9a0c049b485790da219d46958d9f059236c4067969f07ea0324167904d04f6450a6aec0050b5a0cdc6538329031a0ae480c8b0b15b20c042bc8acd05922bdc31381550c364914a4190fc95bb2b740a691c302c2122c632c5ad000a329c92090e895bb07340a68d82835f053c0b581eb030e06bc392827b0eee0b823becd5d1a72362468b849d067619d417186cf0ef9053656e8faf039a12342d685b71b2a12748018d29060231940a6500382d652127d7cfaf15ba16b42458f869fb7475c327906e9faf0cac69c4faf839a16b456e8d8098df1b3c6374fa784fa09ec8014f87800a329c0c694cb0772) (q (ReplayFast.packedGroup 6 0x45a442e91a697231b2c95f4b8988b2114c6b14b5796e62dd42258b7c96ab159c1354b539b06184c6c24b3b9fca495493f928122ba43247954b339d362b22596c4ff24812ca636c96ae963f147c1b94b0d819e0922581d1c302b22e4257fc9771b092bd68ae928124aa2bbe279952695db590c7d54add8d8e2f2a56ac14f29152b2657a94c51b492b1e101828c953f16e45448a9e957b031c55bc0d702452a7e2908248952f13ec9204a898d8a1b2c74c9241098e16e253ec4f1298d29e626993c2819f1b1436580ce814f02a405381e894c71b2c14c829b153d297e62c82b9151d24be93a965c91d31b2c597919f25b9239e09f88b586320b3a459c06906ed22b649782ab2b4921fe7db8f9e8eeb159c133465982724bea255c2c91a7d0b9662182a919c906be05881e8819f4e1c11440c983de4c8a063c18d018e032406782ad16a1033e0638b7b018e0b94064818d000a16a42d380cf035e4dc4a58830909561dd49d28b0f0cb2123419c477591660aa445544ab916a0aa4456444f85522d420d7c18d0192031c06796a10b4e06bc2c98b2885d3113c5c441af85ca063406380c9019e06bcb508309000a169ca5885a926e21b1436586c705d203545d7900908d64b4ca628ab70d5a184c59a42e9800a1b1c174833902fa2c3c17f82052bae138c1a694d285df0b5417f42e9831a001419c8b0f1192113c17482a9116622d427142e9961a5ab459a41af96ba0aa459940cf835e0b94067832b0b56031c2c985e1048e04840f180ed1c122df42c985a7031a1b1c2388fdb0886531460541af8916033e0638b7d019206bc1948b2f019e2b740638ab7059753145bc41af81920b9406785a729622b740b08627018e063455b8279298a2e340ac8b16819f001406482e50b4e12cca58846d091a12aa063c0c7031a0ba41548775019e06bc43f8c62835f033c19b82cb019e031c3ba818d06020bbc1958c0f1a5e35446dc8193059259840d742cb8916033e00280c7194e03240678329165e239c0c640cf800a031c6538775031a0b2c607814f019d0b2e06387751f0d031e1658491018d239e0e39008818f0b2c0648329165e12340638695156e22166b5861b1b151f7e0158029059a4e9232cc54f2d710b2e06391c302c2169c064818d0596122c31380c70b4e16a40c682e905520324002865918ce153c9e34659818e470c0b085a7031a032432c82cb88e20b2c34acebf1b0519662d382e50192001425994b108da12ae19c87df0b4e16a42d586c50d8e07840f180ed0cb20c92165d13d21064bac13d8ffe818f21fc25585a7031a0ba415482e50192031c25994b12bfa56bc24682cb235a300a165c6cf0966111cad785a72962063400286c50672184c13c88850ade1a5442987830596415c0f0832485970814163905317ce0c0416588e1274922162f0852b2d3112ae17288e7096603242d394b10b56063417482a92bfa56bc25591210602120c0f5833f110a364c6918da1093a03a40b5814f28ed22160a891a0895712ccad78447031a0aa4ae68803090612aa401c1eb029e1dba255cc4d060225dc68e42e985d203243ba8ce685d30ba40648ce88623054436984572d5d0ba6063848b05ca031c259844701920014246848305d22f8c5ec8bdb0d9e1844339869110a6210c1dd863117a60c0447442e985ca031cafe84b32b5e03242d394b1031a053c13c86130c2e33ea172c18d05ca0c441558a6905d212ac2458a6489570cdc528832b14b6064c9c48a6085d30c44172818d05560ab453385ab14be12741548a5314d20cfc2cf8a6b0d9e12ac52882e914ca0c0452c863114c212cc223848307763bbc53144ab94d61b3c2d58a5f093a0cfc2cf832914b60c0433a824d14b218c48a342e985ca063418882ab14d20aa452981ef060229641748a60862303241728b5d06222d6424584ab091a2c42255cb5f14ae07b45aa815909061dbc5ab4311831a295c15c8b5b056a2c7c188833716220cac5a7819327122d52188c5ab16a61b5c24e859f16be0c445888329169e0c045a68631287612245ab431183ea16ac5a983cf017a4c8c0ac8b5485cb03240c6877509560b9454b942b0b5629e419f82ab15e203a41888803091a2a0a401c301159a05ac24e81eb029e12cc2238483030e2bfc4428722862312ac06482e5031a29e4155877528562c2c2d58af1152e2cb44018a8306522b641808675049a2b340b582c9062212243c88aff03323d02401c4ab05ca063453c82ab16162c0c3698af708ae200a53cc0c90eea12ac172942b031a2a5c55e8a790602334c0b5848d17c2470c25980bd088e506253cc0c90b5633cc68083cf2c3d12ae3ba80c910fe50ac2458b2d14f2340455e85ab19e60f3c0c68a97066e2f840a7830119a605ac2558cf894f321fc0c68a6d85562ba2255c457095521fe24580c685cb063417282ab15d60014063818d05ca0aac5448a6d18e60c04246833f0d9e16ac2cf862702c22b1c31889772c9221f443f8a7914f620fc9d2849d2c221dfc403846d20a619cc1638a7d07e23a12563ca7317ce07ac3b78483158d2a46561897714ed2a260c682e505561dd45734a6d831a0b9415582a9018e0324a83848d14da07ac0a7876f09062a42497cab5056a308a172c0c701920b94246892f17a925de0a781eb0d9e184c2c6492f999633846378cea85cb) (ReplayFast.packedGroup 6 0x5345c74a73a1f6436c84484eb2a4d06de22382b3036e2af234ac85f05e616e453f869490bf031c2dc82f3024e02dc54f885f09660c042238a9114c229ac5288a7314cd2b062e385c3251d29e606380db018e0cd453c4a9f866a031a53cc0c70b720bcc0938a79153e1a5418083270966111c55e82b316752af65888b5f169e2c1c5a64a9f818e16e4179812714f202dc53f84b306020c9c22381b715de2a7c6088bed17d20b2433a863102d657cc41f9648953f0c040638327036e053c0b083b90c4e43aa0dbc44703e21b5415981b717c62f4c309960f0b1906de22381b7158129fe06385b905e6049c53f8a9f056636a254fc45919e929fe17980c70b72049c53f8c091b7625dc1808d2894ff0acc1808a9e94f3031c2dc82f3024e217c18083270966111c5488a6714a229645358a5b0daa184c16494f32b5a58da534c1eb15a9217e05b8695160229fc58281b7829e06da093c335129e02dc42f8a790602049c22384b290bf2a0c58581eb029e0c041938acd157a2b62179c2f3019a507c06343c187a62dea179c2f306020f040fa80c7066629a436b885f021e0f4c5678be90c6205ac63a8bfe959f116c0fa86d7029e3c640c4485fac622b3c1598be910be347a567d63117a6217c66642f3818e16e45348a5d06020ccc22d82f3066a2b72179c333066a07cc22d86d705e607cc22d86d71d1a3f4c5674b6f8e660c9c5b74bb38d962ecc9dd822894d3031c066941f14d21cb25eec2b319a52eb607e8cd89723050c1fe4b5d91661112581c4f92a4d1f6e022808c819b02dc2dc80c704860334223830106662e440b095af050a0c9c19a8b0316ba2d846658d1317ce185c3ed4b5d816e2eb45898b7316ba2d9a5d6c63103e205acaaa8bfd17e21b3cb374b039a322c0c5d6816b28322fea5d6cb0316362eb45b78baf83da2af25d4c3cf1ac12e663698e8e95f3184c30b8af89723031c199844714ba0cd45484b5d83da0532093c327066a049a59dcb1916ca2eac5b68b078c6259240c9867505924bb441f47db8fb642a2577cbdf19a225dc6834ac199aa465c66f4127929e049c1598be119a6465c66e4a738e6a52d2508cb070daa28445398ac5159e2b040f5873525792a7e5ee8ccf12ee340a54bd6ad1b1129e668082b31b7129a66c382b319d1033606380db01991cb62dc8ae8819b12cc06643718c261cb2066c0cd0597175c54b40cd819a0b2c1b843c18b720f024efcb6505662d324a7cba916ba0acc534485daaae02021b8c0cd048e16e4063826d04560f042a18371018e036495a469596b22e8c1598a64878329745bd82b316a10dc65778a5c819b03340a0d4c5129e1a52066c6c710ba590c12385170b72031c0a085430b4e16ac0bd95d7019a0364193833506e20ddc07e89df1722137c3128a790336043c44543718d8e590c00f801d1c0e4e941f881a88283217406380cd01b21b1cb2185170d962a242a484cd02f22bb422083710782050242ec24710ba2a7c2ca80c6953f21742f08ac908de16e40638a9f066a2bd453b8ae51a922baa54fc0c7050a02dc42e85ab159211bc2dc8243066a0c9c1808d33153e2a4408783cf1f663ea41488ce495eb37946e24aef95de043c57a4a79a2ba439416f928290bb2b2423785b9018e217419a830114f23794548ca9115d52a7e8ce967e82cf171c0b34979864e0b3a42ec85d0aba2a5c54f824928ea25e418080ce92f3019c8a0485d959211bc2dc885d165a2ebc5738d871ae636040f8862f02da1b5cb378d6890bb2b2423785b90456031c136885d175e2cec573810f15dd2176564846f018e0cd42dc826d04860c0453c885d0b862e645738d811b1225e468b485d9fda043c42e4b07960e2b765408b0912ee2b2a53cc3012cfe29e456e82b315232a445744addad02049a53ccaeb056636222dcc5b9018e165453c4abd8592522a53ccabd0b72091c2f049df82f22b722dcc5b90666031a2dcc3010b72315c5bd477d98362de22dcc9df091a1df44ef8c4f157a022404386c70482416c7048a790b72415c0f194f5096611b417f814329a52d4e36586c705fe07a466c96628efb313c063859f051631cc5a98c57066a0c9ca6583b90ef91d5602e875498af031c6278a97051631cc420832726b233e40b08dc096a7031c627828b18e6210454b80c7064e4d6467c816118ad277e063833316a6277c627856f018e33b41808335064e0a2c6788c2b1a1e3c0c46594e31a92362267cc2d1059e21040788cd899e7053ca714ced96a6277c063833517312d4e0638333157a01c40638ced06020cd41938cf317ee33946c28b531a2a34dc396c14f0cea1cb267bc6752be620fa679c45b238e346cb568be499db0c04193833519e62fdc6958d4d1b7a07ac0a7816b059233b4a794cf383e634646c58d3b17f62b561648ad499b31b2c09d8fb4989f031c6278327051a30ac66c4cf1981236ec4bb8d2899db524c0c24cd98d962d5463293b4998b0694b384c7381e2047a632c0b116a9318e22d89d698af1c3c6c785c71b0d13060f984c08b73135426d85b8989f035c0634c4d8a3e0dea616d171184f421c16e9142984b17e41694c0b81e20f125cccdb91752303c6a48dbe96072c0c5cc4bdb85b6432a42ed16924c613e442e4bd7806a4c0a577cf9b1fda2bbc7ec4bb380d6033a5d7d6550b8e170c945485d9fda)))) (q (q (ReplayFast.packedGroup 6 0x33360859046910b221430b86131ad9319ea81802d21da018c1524c5398a6186c63342a784020a9a047c017003e023a5d5d52d2a652c26280956b0b3910465d58b0908212f0626a8bc0999725344a8802c999313444594cab898a133c2ce4ca986f201a43ac4c9583da02f47be4c7d8abe1672632c6c50bb9039607280e698af151c2ef4c4f8a36153260dc4fb099e157c99c854a982308e45f14c0f80ae16fc273823f1fb902d60ef81e301693036821827523752ffe0198eb897db0ab49f24bb3a0122eca5c2c56717092d3e27c8b4e950315bc5404be98b4a50821fac63f07e92f9e01b8eb097c713cc7b74be18a4e58a252dca5b1ee51486290944c959b175c5664bdd8dae12b25e9c015003a02425d9d2a116de4a8c13a9044975b145c27f854c96832d04655845119512eae208840d081e42f25a1c44908ae2d0a513ca2714660f7c5074b5fa21a2d7a5d4c017003e02425d3c3cd13b92e960328e0897432144869840f080243c2161c2c31b452e5e898921b0462460a5c8c51f077a51425c7c06316752da65b48c1c96374d2c59d4b07963642223c9cb070f264e6a5c6d043046240725c4cd69056233825afd12d241e08c48bf48018a42088a161c2c3171e11245cb42c388ae0b0a3afc55b0ebe20022e8c6d927be1742582cb5f1609172e36c85cb095d2e16290947a96e355cc64c4b6fa54209dc9514b6d9fe22dae7e4823d22692da684c8c168efb1df45bd4b658146556a5b1c05d26692d7e8198c951f152d6627a916e96af13dc9124b5589da4a3a5a7c4f109d645b25a6c4ed09e613e49334b3b8a42089258fd32509ee13e48fa4b1b8812459258bd1b904ee4872584d21f082642da208d1f523de10448564b0596123f1c5828f8e96132c249b99100961308f41179184960f4e6c205841323d92c1611e82311f452bbe1ef815121c52b767e48f8f04ee3ec256dcd6915b335541e68d6695a73f148c1822f22612b3e9088277236d2b3628b84fb0a992b1666094630242232c4594abd9f8a44c411e921a957735c42268b78953f311c621845b16492a4602b805522f52a163018b90950700fc7bf476f89ee1dba540c4f124d129feade827d20d609ecade4a79a25a0a0481f4a75a26646ec13b922094e740240c64a71a36209dc8934a6ba25209dc8d94a5b8db2578a52cc763288128465ab8b891ad611346ba49df8d8e147c0bd8b1e87c306541f0494fa082486c89891b909da1dba0a0d4c502822de2406d1ef160644c2404c44315911e4e98c90b48b9f4f742e74787905a1732174cba1274e0ba45c6476f84ea424a3aacbf708b62c4a39ac0d707551cce28987548223111c08845b98a021fc22c8c6cb0ace09ac63280af03d10bce19d86310592203c3c38793029b3a4c0e88312819b184422a935e801b031c19980c7066a0bcc063859505e6003418080c7064e16e40668591018e033456385b905e616ac1808327029a1b2c2598627051a31945aa80af0036008c01381e91d0a19c6218817e8b231644338472d811a09220a6c2cf0046053234ac16b020519c62d48543051a31945aa8bb325ae0922337c2c903ba1e44a7941b78b2a2b1a006c2f30b56031c00681b7174a2e145ac849d067e0c9c5d38b170b3e2dac337830116c519be33a86cf0c620b24406878b29e506de06382f3036e003433785ab1b061b3c2cf832706023e02039c4530c5e05b4039466f818e16ac6068d97093a0c040a78d2d02d6040c1938d4e836f00342dc8ae4801b0bcc2d580c70d2a06dc5bf872d001a0f3c5b8400d8b5616ec58986d303ea08ac2cf87330e6a038c74783451e2a1fe4412936f0ce219bc35990730c261fec42186d3025e538428584e72b0e204c36e8743001a0db239ac32716d11cb636980c705e616ac2dc94ad16de2c6a34ac72d18fa1a5417985ab17521cb418091d48e5b1a5417985ab0b72362ca56909b17f51a562dc872d15d6216453b421580ba0852179c0c706660c0417943718d9e116c25642f38b72031c2cf8327066a0bcc1b8873513be0cf4318876f16322db45d582c90cea1b3c34a476f85662c445a78b5f059219d4a79878929311cd60f888090e6a2fa4698814f10b21dbc69484831a4d1cd60f882b317a6332466a8193199a1cd49a848098b3e0cf4318894f142230445f686cf059219d482987810f061e2c40481d50625284642f8d5318de350242fc14f02d6217a4a7c16b0c6207c436a82b3129e31d45ec494f856607c44a78c6f029e1cd40d8819319ad253e0b58cdf029e217e16481930206414c35b8f910f010dc64a7837117ba34ba1b8c1f106e20acc6078d5115aa36fa1b8c16b19ba2f8468482c9029e53cc081878d0d7653a2179c59f05e60dc45338a5914a2296c53586d5067a18c416486750d2b53cc3c6878b0f0620340ec8e9286e30bcc1b881610c4e284456284472c210dc6179869515022aec56b837116111a56179869508b2596c53d81eb029e1cd40d8819315a51a560b582f30c621a545388a8514ea59241648cf68d2b25dc0f5816b23ba2b6a179c94f159a2a0c56c8a69161506de2dc8a5c829b0b3c00e8bac82232bb456440cd818e0444066941e824f114ca664111818e036c063833514f2217c08880c70b720bcc09380cd016e09b4115869509660c041939357074a05840db83b914e6532c5b28b6d1632) (ReplayFast.packedGroup 6 0x1c5c178840d08ba003c30586eb014a1d0c3b287450526084204bc84309361b7424e836903f21e9423184e5006e353c37c834309921af435d81d503b20204115822f0e8e12fc13685730e86179c38b800f012e35d4aa48dad9c3a364ead98e189aeb390c71d93291c6112fe0fc87a508c613946a783430992364c25f87430ae235d46d495311c3a4e1470a4d758d761ac424d8497255d12fe25f8d749b4b07e43cc83430ab209dc3a18d758c1e36b268ec4e5105e37d46e8804326891e763ce8d51021e3b1a3e9cdf109ca00dc6a78f3f099234749c98e5308261f4a68ec49d093211e478d882f0f321e9423183871eaa02741d48e22800300040cb47d389323592000cd750992139424e849b0002014c0328d1d06aa1e6436e87a50fa60da423183eb1dfe3be4ad98da49a3b000403280531aea127424d8413080e36c43cc86dd06d239b468e8efe9b6339549a28e2d1cee00f432c8e0280030004a488da49b53103479d95b31e2d36966ba849d092e369471692d50f361f241ea85c31cc536966ba825d0b86364e16f8e369aeb0004272879d0086353c72a87990f461e943a886dd1aea13ec7a18d931b4a0b7c72b4da5899a132c24e8499008e04e40168097070e3c7405680b31c4e3ab4104822b0115364e24e849b00a601941b48f089aeb1e7472a87990dba127424d82df1ca635d4029806506d23c126bac4e50086353c79f8e550f321e9426684cb0992127424c804702724e4c0168479012e0e1c78d4d4f880e36923cecd931cfd000607f800100a6019424e849b092e35441eb87c70dba0da4736400181fe132424e849b092e1e742068413080e353c6a883d70f8e1f2436e879b268a00041b48e6d1c5a39dc9c28e7a9a9f03fc272849d092e35d46a783588f3b03fc272879c9b4b0d6c9e983ea9b43389c1cf8f1c87d7126424d85e507d535d60218d751b2713ec741479d893a125c1eb879d06a935d6020803d005e133426584951c46394c08c8133019600b26a9c10d1d651f362e18eb286bb126424d84070bca1f341ae4d1d85be549472147cda7a60faa0cbcd1d1dea127424c81970f8e1e943e68e29072e365c79047cd874e3d6c231839b1e41118e24e84990aae0e120cbc1971b263d5a0cbcd751cb6354c6fd8033093a125c0cb822b04863b2474f810f00aa0f5c1b3c07f0df21f420cbcd531bf6127424b83670f521f2c0cb83d686cf347477a84ff1aa637ec6ba8e5b093a126c24b83670b760f543e687eb08c633ec2a78e9f0a364c1c78644638936125c32586691ea2060c231436786ce153428d8f0c9aa7347477a80491b421f1c36e8d531b4a3d5c12380909b4b36843e386dd1aa61f3c40c8d1d1dea01246ba8e5b1b463c341d18f5b0b7a139c6d28535045602426d2c50d1d3e09049948edb05b23a1a6d1c49d0936552a6d0c49d092e0f5c07f8d931c4a3d5a1b3c49d09360d9c1b493070a12015c74f854d048a37ea6cbc09d070d36569e98d918932126c09583ec9aeb347477a8d752a763d5a6bacd1d1dea35d47908d910f8e364e24e849707aa171c7644d91893a12643d28385070e155c04e8f5b074e38a26bacd1d072e3bd26b9c6dd2a35357624e84971ab5354624e84971aa1354e24e849b00a601941b48f0c9aa339546a7c79d07ad34767648e8709f2127424b8e5504ba1e6c3e483d705720aeca93425d893a125c68e4197821e3b2204fc75b013e09740cb86da9a9b13e4ada475f83fa1d7a6a5cb2f2abe1d626a0c61f0c4216ba699c5ad18ad149e03785269a63150429e84e29a5f00149554d2da70209ec137903497df36dc1144b9797de0b7c16d90be857f16b415f85de8a4f149c1bb46ad8d5a2e5a695cc9d0c26326a694c6430885341e18f94a097df41f416e913895e316b49608af105412bce26784c70a9d0afe15f84b2949f510c1684771976a01e458942bf8b5a17742c482bf1a0e1dc41219448857f16b42ee86a9255619a457982bf2a06127c68382430a7e4b040f1846d142e2fbc2714a17942e286c30b8a4e942f186c3098a169a0f16b42ee86a9255619a424f8d070a9e12342ca8e99063e0ce2693d6412581348e15082a301ee089a68fc01b01e6089c9604d0f80f2066a2fdc5ff0bf61b325f7c63f0d9a17fc2224af38b5a127c67e93cb0cca54a215fc5ad057e177a578c0f304d10afe5f785ad051e129c2dd852b091612cc2ee83a9281a111c334856f07460e742ca83c70ee2343c71282bf15e6456c80d83af021a2bc215fd06d24b6458c7f4827b09f20afa579caf320c6415468ece550f3a0f52687d26f22aa4174579c10d04f62abcb518aac95e32bccb518af08293052403d42bf806a0afa3b8d3790a3622cc03792c0857f08e43b882be9a1314741134d0785420a8c03382431a07147467d8303044d3406367867528664a9c3484bef97de4bf23cec7cb0f392fbe2d68bef0bbd33f62fa85f30d992fbe27d84b32b5e19a467d92c101f603dc9bc848d073a05849bb90bd1aaa05645f74cfb84864ea267cc66526ad33de0f680bd036533c633e83248d1b19cc346483581d24f5a31dc5a5041a20d231cc63b0c72138a676d5c325960e2266fc16d08a63eb266ec6d903ea0f4c2584cd79fea0b748064cd5ad224452042c63d0885020e04280010105334e0269396999f148c3664c559d321522629cc5518a5)) (q (ReplayFast.packedGroup 6 0x1752472c13302c5204619e816b0e3911de257945b08ed1fa61038f8e8fc70aac07081128fa70b7489b47d199564cca3e6c69f0d991f2e40093750bbd18ce26284d10c55173e1e985cf268d06be13180af035d045e03c81f1029e18cc08b47c78db233741e992e48f6707b4a1247a9950a534a3ced46d017d1e365cb922d05b2436a3b3c4eb16b11d1e2e192e087c700f4061c3e30185112e3a3844b08b22e6a3a3cd9d08a62e4a3a2c4cf098e152a38bc4d5099a152a37fcd55110a4dda37ec4cf098e1522153c203054d1bee9d285da8dd713ccac98be28d7b54643a746bb8046004c0ae46b78cc64faa35ac6b521ea498c20492868d6b2394207840524bd1ac620d93068d5f07ec5b146838946129405245cd875e145620d8d56897751bc41744958836546a240c481219a101c86244818826102491e445d89da08f4795943d2b7110e6598814f1779053616486750d9e184cb55877f0f1205321dfc1ef26bd0ef634786b50b990e4e2a9941710790e1631e843c86df1fbc3f142938b6a1b320eacf651eea0b6c7b041cfa74a177a052c51b06e50006000849d0932356424180a4832f523c34840a59aba0006052800108b90296000849909063592000c0010916065a000c001014a192c3134197814a192c00086270932125c24d8197090e36aa052c0a5032e126c24b8b950936029424b8197000230040e78c05093212246d541cf8936125c30386b703aa073c358829303b236ca149c49b092e288451184991b56125433d8d410cb61b32052c483014a065e24c8293032e0e1425984651af9065e1498499092e35e425984470c96065c149c48700021adc0ea81cf0d62125c2418607091236145bc8bf703b351fc357419789322ddc24c8d7d0002181c35d81cf03b21ac4b338151091a2fd2000c4bb0906127424b8d5b09760a4c0008495092e065c1a883bd07e2275c2d7839308720dbc1eb86cc872716bc1e183c90726078c69484e2877b126c24b8d70832f126c24b83bd0976065c28a861b1b310ef625d82930d060efc36386c5077a53ec22043bf89760efc0f18480877f0a4c34184bb08821b0c1df8481871a1d621dfc1e1077e1202341c43f087a078c36383c889770e1424581970932359424c861b1afd0a4e1498499092e12ec6bc467f87860f1436381e3088915ce0f0848089770a4c25d8497090e361228ac49b092e121c6d944bb8976186c0cb44bf834e4fd225dc29308bb125c6b34293890602940cb846509161264241829287af19fc34184e287ab16ac3ac438781e20f221c2c499092e35e2149cd651afe18446be425d8a3218fc2714259809250e2001c49d0932000a108c04d2569076e3e587a8830f00f404b87b106b102b63e487b28003000405684ff0a06076c2f085bd030d076e28184ff1d8e17842e381878932125c6c084831af502b6000819709fe39fc0568499092e12242468d78815b0b7c0b08e52800300040c380ad073a3b82056ce6909f602b477641878002127424b8ef1030e076c3e387cd07a9076e3d28463073e3b820c3c0011de2065c7088e69030e0b7c71f41879cd213246a9803b0502127424b83d70fa21c24ab28ea705b63b2c09b95be8263186c95b40ad9d66127424c84970b8e0f543e387cf0f4a20641c284b91cc1029624c849b1add000600081970992139405680a5007a04c46a783590f321b743d28da3012e39dc7368e711cf611e421683f6814b065c27280a5080e0fac372879f06a902960568e0307520292001c7a90dba1ed43cc838700060d62052c197000202b470184c909ca127424d8497030e368c09880a508264b543cd87c907aa16f47a18f4d1e1210b41fb84831b3104c624d8497081a19341aa87e908b9029626484e5093a125c05283550f361f24098418789ca127424c84970f521b743e587b50f320f541ac85bd00060e1c6d040a58992127424b80a502630f542de8f431cae3d349c28f08814b1324272849d09321f1c3e487a50f360d640018387014a36a41cf8f13270a3be2056c0010a56141c056825d0b8e0ea470540ad89ca010c1ac8d510f3204343d28097073a3aea04bc49d0932365a000c197099200043e984fb1a3a1e643d280971bea3744231804306ba379c6f5847927260b7c6e640978f361f243cc87a5093a125c3ce846307ae0f54085810f012e380c1cf8e70812f03fc3cc87a508c6139401b8d4f0992025c03a952704da09dc16f80ad1c3a364c6ff40ad815a02961cf8e46812f0b7c24d87990dba12741b481f901fe1e9423184e5006e353c3cf87eb10221e8c37c8343099207540ec81db012e0294040822b045e061c25d85e71b4a35d437d86db026208441368dad015b552405680ab1d55061e16d876703b61af414a878d09361b7424e836903f21e9423184e51a9e1d6c1a186b703aa07641898187042204c400786fb0ab20962108c6bd0d76211c3a284be830f07e435e86bb03aa07640ed82770ae61bec3a186db02621d12052c76709361b7424e836903f21e9423180371a9e1d4c1a186bd0d7607540e781d903b6125c03c952704ee15cc16d86fb05261b6c09886fd0dfe1e1439182f1030e0844206845d0a2a182c3a1409789361b7424e836903f203fc3d2846309ca00dc6a7875306861af435d81d5039e07640ed84970e4e1e0c04b80792a4e09dc2b982db030e) (q (ReplayFast.packedGroup 6 0x26820cbc127111a4e440cb80790362228a0cbc197127206c6181891a832f065c15a87e8832f2514181896a824f0c9c093833311e1049e0cb8303024e0ccc4874127832e0d341a894d3024e0ccc48941278cea1b3c309936f10a6210c19981271201065e19988ec82d3223473484dd005600641a68351035607b42b98951064e065c16b82d502ba0c4446c898d130a1274071814f0676064c33a81b10e621ce438c885702d205b49b78993134218f422248d989ba07b473484cb069a0d44a69830106064e4431288d900f2228c493891f1256114c24e80e30676064c0a78c8891b300640d5802b02ba1374337c2d503350c4626e84cb134a0c041819391127a189468742d7832e2544193888d1cd200ac26e82e705ae06ac1888a011cf6271a188c1ed0cde26b424e80e311b206544dc8483137a0c444d848d982d60cf4a0a949a8cdf07b456a4197911a39a40cb80e31189065e4a88327111a19bc45c8301272222f40c988dd0cea07b40d584dd0056132c00c82d502ba0c0c46c86250d9e184c0cd81970212354c89b466f9cd2258c193866f032622f24b1c49d118919be193833d03da237445e866f09ba132c26c84d3069a0d440b481731192111431e814d11b125464a88963057e223473489d9139607b44f480bd079e3c543fc932127d210544b348cd919a12fc45e4967869e0d444d484bf13a9258e44680bd0356009c00c80dd1cd2132c26c859d12c60c044b382b9208a15e44f44967817a06ac1a7835113fa26744b38a33097e0ce24b3c33d01c612740f6819503661cc438c816b11a9258e44681ab004e006406e84cb09b2167405e89630572402c8228579040e24f24b1ce7f126915ce19a81ab004e006406e8573004e136419582690d522eca2b9c88d091606ac2b98e6909ba132c26c84d312aa259c4b183d11d0a0c041838945249e58c494a4e8589a6136426584dd12c6259c0f6891705763a1426e84cb09b2134c4aa8967252a245c071938f268d1cde39b84149d07053c711457389b215cc19586a91d0d15ce01384d9069e0d4419586a104d23a0c2b993da9d3f2664a698a229d270ccc1948af0947f3a4c51f86d9148d3a4e36a86d714753a360a688b89d0f46641218af09387261445e89c312ee271a742c3cf07a627f2741c02b0042009c26c84d315e209a40d4822727b6079c0f182fd24b939fe15a80bd040e402a73dc49d0592244c015801911ba05740b5814f020642aa3fad3ff28a61fd273bc63d2c8539c60ac861b2d3518360c9867506761b442d083d101c612749f49489032e1cc42bb87890f7a201c306943327fe22fc287875e9cd316dc1a6834f01f60f2a731c5ab0785395ea2c94232881394e1a6835102d605b47214e4781f64ae2721c99129a6281237dc4c509a214f437d4e3f8c2634b271bd2a91a8538c618193d49c5b350c70482a49c531b3423f8dc09c3b0e743ac4b89812601943f2934b1712024a55ac2b1156937062fd83fc833f067c19093529b7b17742ef851b27612e267168b89018e01943f28e1d1b7a38c42918e369b7b2e246de80c71c3a176c7144dbd9712031c03294c30fca38745f08c1f1b8236f42ed93649c7711bc3564dbd9712387406380650fca38c42918dbd2a8938c66e48e3b1c62131471b4e3b899e38de63994509c631f342ef859c9b8309ec138827f1b8236e2716cbe1171201945e98dc90c3a0c9caee8e09061232e46ac4e299c5231125d8c2ad176138a6b3c8c149c4f4954941841321c9388e0f793ac9c3b2e242a8851b172e4aac2a74e198a4618f4aa24e158ad60c7c1354dc1a96643fc11a911e9b430194a644c1f983e08b46d04c1fa04208ec8034b899c2a2e245cb86690bbd2e260328b8901e2307a5c4c0651c2a4dec5f094d92bba0ddc21684c509a20d7c5e983030cce0b4c6e08d8f046a42545c44dc19b82311270acdc900ca1f947818c2b1196536413983771c1219ac26284d10d9a1a6c3154b978b562e923c6cb970f1938462ae855f0d99382e05394de9c0f43dc84182db218d1f863f094109633532c0ac8b189c0715742b193f69bff2aaca6b8cbc9bf7131cab54df59a0e1b326f5c1771b652d3e2fb83fc969b2d345a7914d09ce452a6f3c61f0c42138a6f2c74b0972558a6e6cdcd0b8e594a6e6d2570b86499a6e2c3d32d2d370eb238b469b7b191c18442738a4618f41bd425b84e60a442ac8dc30012096a6dccdb9046a08ec8874db9a2da08b48d54db7903e12da6d9c63d088136c615292c11b5b00146534d7f8ac635fa6d5c287296536a66d49105046a452a6d4c23b045a46526d2cda5047608b48cd4da5a2b208d48834da1846a405a6cec04106b13666275850d284d365e2d6800c818713ac08680c29b271b1c2ef4d7f9d02099405782a49afb45742e3916699bf114c0b6913b19bd35e607782a49aeb03c41ea4d6f8b2617726aec18d0bb5356e60a8aa100f22cf26acc6472b3d354e8f482d921791e363c6914e9aa311e45424d4fab024d9a69fc2c9262253bc69f43e780ae0d2436e86db07ce546a6a5d37d0a6d35062a086389a3b1344264854898a3089c9ba806705453016282862a980317dc23c83fc8e3705ac38d905297eb098c07a8d4a977b08f46284b9b84ee13cc11682910b864aea5c9c0e519f92dde251944696c71344264854e900b1b9c4024b5981de) (ReplayFast.packedGroup 6 0x22a649389e88ca7249c4f48653118e194c48d89e50d9e19d40c9833b03d6394c093897b115227b449488e101c2224a494c8a3069a0d3c1a891a31416120c33f83c311e2167c99648a9893a22a2329c9e50c221b3c33a869110ae1ce442988430326228ca4d84d90ca5249e2458926923727941a683511235249e4ec89cf092223d44f288a303de242c3fc93212579247e1ef94ec923718bc3188e42921f0ebc4874917a1d6101c868490f86960d3486e8407219d0f860a783e092171b5c9d048c9a0f2428416d90a88f8f07d43e348c3869e0d4440395090ce6230a26cc4dd09961364269834d06a218bc31888c929a622e2480c34d06a218bc3188e9e91e3126c24c8a1e91c30d341a78c0a919b0d3c1a888cc86230d341a8898d29a627c2097c6d711460d341a88653025e18c418848d9869a0d444b894d312f922a62d295aa877f228c1df935f03e622a246ac33f11a3049c4c048c3945e12fc4de48bd851a0c9c13548b18b42168c4fc8e691301228e45188c3089a273a451c8a313a5172e1e685a10b95228e4e784471cee230c22c89e4911b08bc1168fb88fd31ca4898475fa3ae2c5c89847298e5240bc13d91b88e5309bc13a904082c7058c1b1466f824e25ea270c4e109221374265862b005600640b1836306662562270c4dd0056132c00c816509c218ac33744e18d4e0064015816509ba0d8c4ac88fd118e0cbc0a782d51c0d0cc601a84f32b264a5a013c33106a20d2c01384dd0056132c00c84e10922273c314816510a1138619889e5004e1374265834b13d21894309926486630d2c013914909c20c1419844e18696009c7ec84e1124608e48a44027824e25d4270802b0042009c26c80190e52332c13382a905560ab48eb8923111a27842c98307096627a44f289d902465ab406a88f48e531384015801904da0ccc47a8ab7111a1ca458188c302ba59b2394c2af024e25d2337c363139d0cc61a584dd00562624169922705b60b64164926521aa26a426e802b09960064315833102c9138689884dd099613842b9c6a70c55138600c921f05b60b7c8f1945d216d1206780822d169511ce27c9296889752f404043b78c26487a10ac51304290d8e1a5835121a649941a0d0f708124a22188c9a529a628aa0d8c56f16dd065e2238ba082d30d341a78e62824f065c0938169003206c401084d306220c1c1818227294a0a1404893088623279426e84cb0c4a0064015815d03620c9c1a5834d06a2285c18888fd11520b5c9cd961102aa534c180846b11c20afc844823929ca242a188ca1709ba132c3128327069a0d4418889c7136222f4367815908b207ac99d89c329a626d2188c4dd00560c9c16a831106823a3446e4341832607ac0a790cd059226444d286750d9e39c2188c19306761374015832705aa39a4147834d069e0d44a698d9b062207ac0a790e11cb60d045008a2b08960edc6444341829e07ac0c986750d9e39c499d8a0486230d2c3c6834d1b3609b426e84cb09b20d04269834f06a223744628b73119205642408b0706c6340487890e10be213e43af42d791e2244c0a688ec83630c4407782d703620a92214c61326ed0c4607782d7054a0064af7812085af03bc16b8a630d8e00ac010831106020c1c0bf9643088e26244f288f513d225dc46143118032008418842d7803203bc010829f05ae0c46048812085af03bc0d8c2410241065e0b48127090e0cac01384d9066a09a49fb86cb0d8e4fc407794290056008426981a903d24cfc17d8307048205fc9849643016e111c24588f513b2275451f93f282d3049c199816901de009c26c94f1032e4fdc1948268832f1b1c36586c505f606fc92e416981de009c269833329e2521c0e39308824f05a409381b111ea0ccc0cb82d7122e0cdc183896f12d60534194894885af1244265848d111a137426c859d09120c4431582d68623292c49a8a3b1466283c18381f50ce6033452342d786960d4415c82d7143607143c942d7857215e498a949f1415065e24682e709ba00ac169888d05ae124406d819685af0ccc24884cb09b20d2c1a7859d0755065e26e84cb0c560064115802b2722065c0b18d0e839b03745d941b185ce223473482bf0362073447c890711c20f3c45496311a66243a0e6c5ad09b20ccc1948af109c2090c2ef41b180421364269822b044e3a4c01084d30456089c00c84dd00560b4c44688a927220c240ae8079160a19940cd418b83e201e4239412782d2137401084cb004e13642698127031622a40e38329066609a44588bb30b3a16b457893db0912177c0f3868904864b4c17e8226832f137426584d909a64a5446e88d5262a23420c5c429024f049c0c581b10606065a0d8c337121d062e093888d03e20d341a8819729a60c0419b890111c205b4229807903161c9c3fd8bdd120e0afc48594e511f9065e19b88ec824f223473484dd0996049c0cb864b0c4a06c430981cd060223b44a2898d004e13641a6834f038e0ca41348d2d26ed0736325939106121b3c0f8834d06a2534c16b80791256073449442d78c261374015834d069e37e47f18fdf1f4207e416b820711c20714194866e85af0d044aa895d076a0ebc03941b183e239a41a6834f06a228044b789a501c6534c1808a2b272224f40b6845300f2081c15a818b19be3e5c39483af27d9065e0cb8301060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e0b9897301f60f4c1e889f6854f0f3444740fb81f616dc1534173891a05ca1a8c48307290b1626f84cd09b613545e441cb857206320b9c97310c2540c1008d4304064c1414f80df0d8e2f3c10281e10d8a0c940f1859f09be00a400f8025002e12cc223848b09060ff4162836307660d4405b80dd04da05cc5018a29136621cc47f83b5144905ce4b995030402080c982829f0d8e2f3c10281e10d8a0c942cf8173136e0e4c477417384da12744b995030402080c982829f01be1b1c5e7859f0676072c4888a49134628d40f6819307a20dbc31a81730cf21cbc2e0932c83970cec24e89732a061b1c5e7820304020a7c06f859f260a19d40e58a07141a23ec4c781990da207b41be41cb92e6540c3638bcf0402080c98281cb10ea240c51883b583da18320e5c83d039606643f988eb0e7653fa1d9c8871112226444881cb11290d8e4c589eb13de26ac0e589f286a30d441b188eb11de240c0e588fa86c70d8c4db8393930626bc4df89c5067a18d436893e086c70d8c2b7836f133628c40e58a0c86df07b41b78a19072628d21b7c193067607b424e86750da2540442b884d0f8607744038427117d0d8e1018bb3158e257c4a18957039718d40e54351940628a44d988ff144a287433986d1032607b473842c58d8e0b121a7c2d903590d360f880790309009e0d380268697005c00f808c86830c1c04943118a3a09149c542d78a1a13b41188536838713e4275913282d301040b441978d8e19aa0b4d35506b505966b28d351ac634fc6894163a1a621440cb834082bf006434086851a6100ae2ca85dc804f08141018687064900862388e9a803300ac183815f1246008426982270056228c01080190122009c3348b0482bf0c0c015412f850a341a093c037089500ae01588f51146279409789d9024e259c48587f9264207bc2a989ce80571244015412f891600ae4f4802b0ce6049c4b3402b89ba132c3118169139e2794308802b1e6a05940e1812f076a1b3c24e834d06a21a4442688070c62057ca698988825f0d34937402b939e279430886cf0056070c24e8127069e0d444de88d5120212fc51786730d22213446185a511a100ae45189e502d2273c09782d70ff6210c50b8127069e0d440158163130a12fc4ca92c9065223b20b1c631077500ae253834d06a2534c4e784dd0996188c451802b003211ac0b1412f942e05a44f288a305ae1fec421812e8387273c4f283bf038627644f4812712ce228c4f2816905ae1fe441286d70ce61a420e1c9cf13ca070c24683b28387273c0b484dd0996188c09389e506a227a41b1861124f9057e4e78169024e27940158019069e0d440e18611138e28ac46e84bf091a28dc0af8aef1225070e4e7816909ba132c311802b069600641a8925b24fa102448b848d02bd05a64e784dd0996188c09389e503860dbc0b4831107be119c1d7842a88cf10240158019069a057c86e43df93ca27a4367834d06221374265862306a249c40e183af1e8e05a4093834f0766259c4e588f513a60f0c317859f27c10c461df89e482d3285c24681c309ba132c31189e511460d341a7835102d24a2493883af08d6106433f831082d31224246836f03861374265862313ca102423384a907be05a2233c34d075e071486e436f86de122450b84dd0996188c1a5835124c20dbc1a7834d249a12a41ef89e5091a05a623381690623280418889f913b62312233c9cb069a0d3c1a888e10cfe225c2338a2289530d341a7835113ea123447081690cfe28bc44d846787a6289a1b7c4dd0996188c4f2834b06a20dbc1df926086df0d2c26e84cb0c460dbc1a7834d249a049c4f2842b86c60ece1a6834f06a2106433f8311140223e463788c486df070c26e84cb0c46049c4f2802b00320d341a783510c22102c4e384bf146e0f7c515867f1402057c48741c389ba132c311834b069e070c50b925283870dbc244836f091a13742658623069e285c1b7835124f2102487081c3069a49ac78f88a324f60d2c1d5856f000227941a6834f06a211aca69867f08561b3c2338901145e0ecc4fc446793ca1b3c23388b9132a07cc34693b31095119e4f286cf0002049c31889db118a23341d9c3b318d21a32215c8a3148623744d286d703e616321b7c9e506de0efe30889e886df13742658623005600641a7835124f210240af90e086c7274c1ef896685af1b5c2544165869e49da093c127091a279432988fd09ba132c49386230616228c0158019069a0d440b2836305ae534c2364127915219d432989e5024e241c47e8611077d049e4e7848913ca22a4308812706de40b426c436f8cea184436788a30d22214c42183ba824f22a44f28127029a26620e5c91f06de20f2093c9e511521b3c33a833b11460d341a894d311e2049c48d8a0b141228140cc846713da072c40585a50cdd072e3ff87e70f2a12b425493fd03960ebc2154467914639a4470816912f6224c5078cdd0b464d22093c34d06a2534c47889e511521b3c33a84dd0996249c311833b069e18440938a23120228bc41e83df0f2a49e4938880b076a22c44fc81691475049e45489e50c220d341a894d305ce1b3c33a8865143e06642338691109a049c3c4942f11b1119e451846709c1219647888a913ca219431786110d9e19d4066869103ea213444d81272a1223844bf85a513e9) (ReplayFast.packedGroup 6 0x26ac4e285a51e2a2e643fb87f90ec61ef499094450322085448e82af295220d405c80bb0369085618389c117a222ea0dac87101f607dc02e86e70eae1d749ad9441055e247410a8307138258c445d41b1864e23ba039c10500b60d841be80fb00e625844dd8905017a009c0f687e3145a1c340ca932119ed01ce0128361002e037407d810500b6080c0fa807311c623bc15580270656240c48881b1043d01ce0fa80fb00e6055c05e87e30e1a1c4499087fd1e2a094c0da8159135d094e013832b1469055e4a3802712bd01ce0fa849701f6038419f819502ae251c4a9886f065616944b68f150da6087c3398b9925921fdc23b8e230aae201c30c807282af07d407d80bd0e6e1f8a082c05b06c20df407d833f10fa223c434889d111207bc24e80e90b4a009c44c8195064e220c19588a51e2a1b4c10f867317324b243fb84771c4615ec2ba880700e7183c3b3838102ae052c28786ae80b70d841be836f00b621f41dd889c80b701cc1b7836113ba03ec19f81f701c2041424b81f5066a165456380b702261c2c38687110ec61ef499087fd054e064c78a84150e3206b44ff887902ae052ca228be92882016c12986e2854f0cd40fa80fb11ee0d8c488863b0da623ac2588303054d04161be89d680e70dbc1b0837d01f60cfc10281f70402222c1578363020a27dc43b892d0b4a0c1c19a8a3d119e29040a68073132e3564510436381f60cfc10281f7040223dc43588df0b4a0cd41838911121a229c0a6807311d6356447f410581f6222c15780e106de0cfc102820103260cd4b4b893b060e293446d86d710be04141b143bb866a5a5c452436f86c227741858339004a005c06e83bb05890d8619b817393ce0ca419988d106fa03ec19f820503ee08040b9836113ee21dc4b089bb0b4a0934a2087650f165a7416489971ab20c0c51088cf00e628f21b0c32906660cdc4d389c90cea1b4c24b80fb067e081410085a506c21dac4059441049a18d44ad8d5912860dbc31d8307122918d626f84cd09b613543178635249e0c0c4a143618ffe0d820b9c0fb067e0814100888f113a220c444849d0b4a1b4c33a824d28821dac3b287690ffe1f0c3c586c117d25a74a1782c90392221c2588d5902e523461be80fb06660ca419b8623060e0c041b782ab113a21ec4509631110d0dbe4b6836f12851b8e37187b507150df6245837c869f402c1a7903686fb123426684df0c560df21a5c34b04912336124891486fb08141be870e918f2fb444448c589f61672226cb4116862d142268cb2918701b470248b9816615b413340cd83ea0332186c675061922c65f083c70a4d11de0ca81ef08ed22a61e981f52755228e13e8b028d7b09ec08480350d7a304231fc43d1d3618fc169436baaf20daa44fc4d5099a153a29dc04f2a2114e6b168214896b14ec25a8538913700ccad348978a3e333a00cc0191bcd1bee00c86fa912700646a043d780320f5a12ec01904b9073e00c81ce912300646334639803218e243ac0191a6121ce00c8cc48b5f00642d74865803253d2428c01926d1213600c92f290970064a33483d80324e923f9c01926d505d600c817482f300640bc462d803218b2016c0190059138e00c84e285e3064c0a781eb0c6205ac16482f10f0a1e0439c87770f1606b41708275061d1f9e4a58d048c6f1f9c13786368fcf446c13890128fa71f4c94e45ff9ff20b7c81a447b99ae406a1ffc5ff08f60ffa3e9c27b04fa41d23e3c7d322490f7e1ef8795845608045d48b048ecf081410082df22051cee102820122ea41da397c9c9174e275a38dd4b904562ea21fec3fd07551a4636285de8d1b07bc233467f807a0d5a337c0431a9918ee157863a8897298c2254473808611ca329c4f90ecd188e77380fa825f02ac09740018002392a306c0011d7917060008ee48b3f00046f4455380023cb2270c0011d2913760008ed089b3000473944d38002386a265c0011e61130e0008f10897f000479244ad80023cda254c0011df911ae0008f2888cf1b4ca32444b8ace23a2215c26d125d109e142968c883f07f49a0437183d60dc21fec48907290f7e26f84cd0cca18921dfcacf22590eee101859317650ed60cc84c2876703c43ac439388b61f1a1bec029002e0572189c24d134d0956189825506290dbe4b4814d128d0d8e5148d5913450cf638b8b04861b064c73842f391160bcc49042eb899a13542a6425584aa0baa179c07911810a9e453845b121907361008b04839709b40128203002e07320b9c41f112903ee4b981730396218415380fb079e0dbc44f41cb82e60d8c4b981cb10c2540c44086c7179e221c183887b2c6222820e5c17306c625cc10282010406540c982829f0d8e1b140f08bcf064a0bcc498891d12320b248f081cb06660cd446f969712750bce4b995030406080436286cb260a03fc26683070696315412440fb81f60804101930513f505ce0b9897301f627dc1b1892d06de28e42d0849d040a080410188612a060a7c44e82a70d8e1b1406f81e1179e0c944cb89bb067a0c1c4678a3d03e21b5417982c923820c3438d436f8402080c982436392e60804101930512e603ec430836306de0a9c44f83cf13f50dbe26684d5045608042a68b5e86c725cc430822b02e6080410180171472227415d82a7212e4c72153c17312e603ec1b182a71139)) (q (ReplayFast.packedGroup 6 0x261c4f188c1004a00a400b802700ee057402d88f280ef0ca419b89a7029a279a02dc0fb031e217c15589a7064e2532013c02501f608140148203002e016c013815d10fa053c46482910e75009e1948337004d016e180888710f6016c452833506560cdc441888905e221f202dc025040a00a400b814d0c26222489b83290171009e452814d1111007e4458027020a016c4cf8301003e080400b893701160cf202dc105022a02ec02d80fb099a136c03b899b116e0e4c4cb848d091616740e54077804e01dc180801f0402005c045833d115501de08281150176016c01280e9004e03ec1028029003e07dc1008203002e0c040458717013e2c1403b893110da44dc88991330c161854128852d0e823c9a02dc025003e005c4a183010116016c04f40bb822a009c0128335066603841028029002e02ea08ac10501f60acc157899b060224c2082c2e7004e007c00b8309011a041207ed1e124260b6c89640e9840a0804074407780ee55d46a9407780ee0b6c16f84f7235e42ac0ae81c1035640dc13a8bab252d027e102811280b722bc03c8914804f007c00b83070116133410084d50a9a2c144904025804a027c2d580fd00b6009a07ec9210f2a199444f409f813e03f435284d5066a0cdc0e5891526361e5207ec4df099a18aa04fc01f099a080426a801700b61524396405b803e080400b808d0cca0922013c4df26b21772012c0fb051e007c01280fd004e222c04f805a82273e3ca028fb881d345dc88082db2311027e00f84d506ee127c26f8205099a009426d80171392122c24188e5139a18ac4f383951b36186c1d7809e81c3038450c86131425038630d86171499027e10290e124660b648ad40738c365a9a02dc9c9079e275a013c0fb00b6009c0398173013e07d407082b30db2125c2d187c50f7a4b9c3b68715104e4d3414a81150226525c2e980550062156427382370b062074410875b0ea61bdc38393671e4e0204a9981931021027e02d807302e6064401381f501f60acc2d193ef117e03a40ca85d101f604d41bf8381068e038415981f7268e22a44e885310fee00c402b84e70a161fb42c192e9103a19dc04f83e708e904d61c081f501c20acc36c85a3269a395c3b587630ffe1c4c41393f9022a525c2e9803109ce04d20cac02702e607d402d86d9036203ea074c17300b601cc0c893ef004e07d407d82b30db2168c074876b10624d34a4b85d309ce06540d8d2e5095d0656ad187b90715064607d89ff066a0cdc195895311ee1ecc4d540e983ea1b64074417380e6016c01386d901f6223c4528337066a0cac43e888311120ab412694410ed61ffc9fc407380b6009c0b980fb00e621f478a87fd105a212444183272d2e22220b9c02703ea016c07d81730566168c2e8417382e615e42b780fb13a202dc07082b3115201c42d195e50a5607d436c8f15262e080456388cc82e715e407d82b30b461b640b9819127f603ec15980e10b4607d40c8876b052a4d342b885770af21b6424b82010a5606c43e28715022a044c038823700aa0654124886c836303ec15980e10b4606443b58295269a15c42bb85790db2125c9f788bf068e01740d8819513a106c607d82b301c222a20cac79101f60cfc0fb8031046e353ca9986750e02202c04f8254832307d43ff943482e723dc199895281d31ffc257402781d2009c0b988f2820b133410084d504920c1c2a440e9804e0cdc479407381f60ccc19488c71105009e07d805b004e01cc447889d1112127407481050322229436880fb0b46065441f81b1110e0b240a694f311421e3c1838769108a22020d8c20504023564181889510f62284229862f2c91065610282010f125424a7982c9110e356418188950c5e22820c8c335110504160c980fb055a2fb412688a528821d943c583150cf2121444c407380b6009c03981ed01f60384159810502261c2c3b1934d01f60c4c16241058052007c0128017017a332a039c33500b6009c4e480fb056606ac014801700e6041449d83df02ba063c46d41058356137c01484cd002e0c1c0ae88db0c4a063a039c0fb056601cc08281ab09be00a42668017060e0c040ae8625031e22dc0a688d6831f08140a78157a17a42ac16d907a820b06ac26f8029099a005c183815d117618944e0814f0c2642f2039c5bb00e6247404782eb039901ce07d86d101c20acc2d185bb003e005c0398303011604140e6852b0ba620c441387130ec6062c31d88b6820b06ac014801702ba081448c88ab0592053c85540738356137c1028029099a005c3128073126e184c05dd137017305746a940738e2e1e5202cc16b02da14e2013c059004e0cbc4f340278052007c01280171996016c02c807303da03ec1598027017a1f8c3869321017228d40ca81ad029e236a05cc0250356005c06e8205040633c40c7834e80e70cac452405980b61b44013830b01f6168c19380bb056603840f6883312a621bc0ab849d032a19cca0787f50172016445f88af00e6526a05dc6d101f6226444186730af220a442440738da203ec2d1833f0e621ce43b187ed100e215c9a693d10a1e4a442f4841e80b3065407d80e1067e07dc3df87c50f824c843f788250eda1c74360819103664f449b7829500b2144417680bb0bd21094402405b86fa0d8402d810500e6275c13680fb01c207d40d88335064e) (q (ReplayFast.packedGroup 6 0x1f3219ec0811be90cbe04088e4862b02042c241af810206ba149c08105250c4e0408cb885e7020462a42f18102349a053c081014d0bb604085fa85d3020467e42e781022fba163c08118350b160408e98854f0204a21419d8102067214ac0811095094e040933684a3020492e421f81024e1a10ac081267107a604092d283cf020496f41c781024c3a0dcc081257d04ce04081328367020436641b1810207a20cac08103724afa0b9c3af00ae0d9c1ec415b8102230c1bb41358b8607da095c063048a500a094c4d10992153208ec5130e8504563a586e12b0d03a655d80e78892115c5ba40e58b121772070c66919f502ee173821481031074040409f849e1b6a040c08101d2039405d95fd022a014c0708e891cde374c1f28e2f0066060c34180e7097a027c11b864d26fd0386afe80bb01c21a0c040811c822b57f405d8081022a038410f811d9c8a0b7c78740e181c2039208ac4a3094a0dd473740bb810202ecafe81728177039405d80e18102127c25186c90cd62b2205dd5fd023a039412980e9022a04ac20d808101c204d405d815b075e0da402980570251056e0ad82df072e39220adc081072e3c8a09ac0811dee0b7c72040bb81763932095c41b094610046b1412984aa065208ed5fd0f561fac37287af0df21c84072841b022a07e41a280e90102127c25184a501c2047472e8dfd025610140c1803302b6015c00783ef07da2e545c1807d08c20e042f683cf0dae11da08ec7ab0dca106c36581e705be13dc2f284031b9e2e741f78125023a38cc17a8243059e0e0c9ba411d80ae00d43d787510dda1eb40fc83450a2608bc39e8213252e1554147825104da593471a411581ca094c0408e89026a39e420d8403022a1eac37283ef025657f4717411581ca03a46e9805704a639e420d81291cce1b2c0f386b1092a0db472f80e70a120bd4121825504460074aae82a2820b09540e292ce81cb0394afe8e5081d304a407481051dae394409b8e9c820b04140748081094a57f407081731cba38bc5ce83490bca100c0fc84f729b20acc7228e3300ba144c08a8e4100865864a754115894a2e74a6c8e4507460e5c72c8e4d1c92155c1d7836a820b57f40748e51010212940b98b9d0836536472240e984a6020425280e901ca0414a6c811508363c3c16f8e6e822b020412980e9080a581a05dc0810175041604086c90cd606cc072c0811ea60b7c73e40bb9e720b7c73a4081abd656bc35382c7010204140d8801f01ce039425e8e791cfa39ac204804109d60d6c3cc87a30f361b7437c86e10d6239bc05d8f2f098a047205dc1151ba602ec44d41b1825202047334105858e1a9cad795eb02521b2c24f84a326ae1414332862b0746039c2fc85d91da63b6476a8ed70b7a101416140818102041467c80e501ce08c427686a7170e56bc09485050c5617e476b82c51bb902060828cf901ca039c0e382c7007e07e45c395af2bd606c41ce8e39052a37847748eeb1dc6060c05d83490256027436f8080852b0b1cad795eb052a103c153429599f2071caf595af170e0b1c07380e5020a06c471c8231218609ec14a41b1846213b40d882e91b9638840c18bff265e0202174c231036a37dc35a8f4f030653e20dac281160506c66f08e131dd63bcc0c18be325fe0202082ccf901ca039c11881c72b5e57ac08281b11c263ba477581b5098a14047978ef31dbe2f8c1f486b0836b041409481b11d9a071c7098cf901ce039411884ed097a1a9c3f8864b0a6e206c3a895ff1d6906c6ad78cf901ce039411884ed097a1a9c5c395eb02524d5c2828dc90c9618ac29b85f910263b5476b81b50dba1ac2082ccf901ca039c11881c7058e56bcaf581b11e7a102408290c283630d4c67c80e501ce08c427684bd038e0b1c01f86a72bd6108c1ad90c30f321e8c3cd86dd0ea21b8416b85350c9616ec17485b90fe2131479781b10502387c3588e1685d333e407280e70462071c0948e0f17c609d476c8ea5032314040c841c78d4e127c25081c709250b1e3538b8702522e7400f8e3c823b1fc4325811c858b039c05d84bd093e128c5ce889b05d2352a159c06304a9020601a8055045e020212ac2432ba5094e1ee95eb2bd205ca10ac64b061104a612a82d90252051c163849f0942094c07380e12b5e57ac35380e507f239e4202821515fa374c08a803300aa060c44d86f50e3e056c0d58492854f102479e429581ce376c75a8ec300aa13ac5ff932f1135094e0a382c704a5095616395fd173a094e67c80e0843f128c252851b06f5085620d86b12ab254520fbc27d04720cc20f2c04702b9073627e866519f5072e28e854c836b391416c8ece8367127c2518ac8823b047429b41b19e8a1ac478541959bde37543588dec8323158c35282870b39063e08584ba82e7128425180e12bce03a472741358bca179c73c95fb1ccd047611a82311cc9045610592f9046e374a082ce211cfa09ec76140e99e920b7c73c40e181c2397471782db1c79038608e8edd05b23a2205dc05500ae079205ccc610c26317a04fc4e909da3a22047cc2705be2f6a045c5890b1e138a03bc1f3029e527202dc51709fe3abc1bb4027808a029c01640258c7e05dc21f401f89fa19943f84017803e023c179801f004a081401480170336027c0ae83330c45007e00f8201004e151c1a540278602) (ReplayFast.packedGroup 6 0xa8c03387368ebb32ac6d68d228eaf019c11347318c261f4a338c75d056a0adc533437580da19c41ba934b012509fe60f827f1b710dd6338806d04da01143f295ef02a6094a040c08106e919c698f86710e620a6c2ed806d08551cc6398806d263e4b0421547318ce201b414c85db0d4b4c7c21546718e621a9434f826d0162158c036828f01f6165c1958e810036008c07987570d8e031c428819706060b3c0d886710c091d5e14780fb03660a9406e85258a4a089a398d3cb04da58040028cab0eae01b43988763056a0adc533820704da580428080050ef20ce449f831f029e1d943f081b30c7a2becaf6876726551d96533814f0c260584844473184da58040028cab0e621d8e1948e811afe006c07982fb044d1cc63ae826d2c0200143bc8339127e0c7c3b181b30c7a1d94398876787ca12ca3b2c14f0eca0ae4af68c588ecb57b454747638eba053c0f5826d0fc21b3c3098309267606cc3238a5e8ebb294c15c8b308eaf09b40778db10532177c13680ef1b6202c40d8806d19564cfa3a0c5ad051e03ec31c81b28e77111c5994737843e089a398ca9305723172012d30b00491cb680791168e534044138911880db4f2c03647218abe1c7e34084e28e3b22140a0907e8e2b361438a8d8a8c872ddc32184e28e2b47545bf4713a4560b6486c43ed9c0e0fb4828916a819b07d406686b31d2d1bd60a68d828dcf2dfc5b3814d16c119de53b8aeb14ba2164574465d8336363c80f8d9a8c830c1c33b40838212020a10ec4791715086e1b3837681bb191432084e280db0874036826d060e031c10d80dd0fb6023402386df0c460cdc38540dd843a01b406e86e70cba41bc37a81832bfa1b7a37aca5d05722dea373c3070602087433b806d043a0c1c06e826d0fae12cc31181410dcd03761838301043a19dc03680dd043a1bd2386d50514fd1b2e34d81b281bb0c1c180821d01ba19de19483370c1719dc365860b029a34e415c8ad081bb08741368307018e3a4406e80150fae0924036846d08e2188c3768297067a10dc0d8831d090606a2385c6270c761f4a37ac62302c21b7a376cc130ef51ba62b481b28dcf43d413e9082843b09b498f8301060e031c6bc821d290d1b8e36a86d71b011b7e7d38ff504fe421a366c65b03651b266bf82a080db0c1c03686c904da0c0433b80c704560a3c1208d4302a60a8412992d7067a3a043ed808d062e0cac0238cab0c1658041bb8613099214043248d9b08325a24888827b20491b2e6498d168d9309b40638d79043a0864a43806c8d83142c2e946b5a23e09c480b46af8e524054138911c8d0711640aa81888c6f0d8c0a2406d860e01b41d4824904da031c34193f70c6e0a8a341c50304da17fe354960084bf09bc13d85fe83ab043408781d480db0ea4124820b04da4c7c18380c70cee19e431b825f0d5209b415180b10362182c309826d09661a0ca8294b7078e01b4059833c8d0741b413d91628c6f0a5c31b467997264d6233bcae90572361a31bc6a90ced097e15186a90ac60c1c238848d02c211b419c805104be18da33bc26d161219ce31d8d2c8c7f2b2c5339023160118ee31d863f15ee0ae46d3463f95f20ae41dc463b8c36185c58582b91b7d18de14780fb04d205e431a40b1863a02c47404635863a06c20b3c1672045188e2bd82b90c33532c58c8b7287cb19840d9406d80da0f920b4c1df10e606ba005c40f03062ffc0b487a300161be444d461583061e5c99780828c1f01942938e2c8c172bac15c8d8883b7076c1ec45fb82fe06c22f6c2f9083d025613692eb099e02ac1318a9504920c041148011012917a6120940a8bcb13aca1345d98bbe0c1c06345d389d650fa21ac4352bb9174602a850d2b1916e610f8228826f04dc01645a38b1e162443a81ce8b0b2b243af450f8a1e1f1a2c1c05f249515ee2bd815502b229422bdca61029e29ea2bbd3612ac915d689b929b2449137e26f8aa08ae329fc53c92108a731a7c16245318a7e022a1f4c06107d20232296c6c70bb914460d481b089bf137c647450f85be354a274ca6b23fd137e1e78c9689b713cc97092f7252d11de1238476897b032c31644a584f6129225dc253011912be27984f721f91296086803b0dd2128e01d95c2894318f40bd449f8502155c375449581ca138a23bc093074a1122072c5a701c911d6a5982670eea133c2ee854c8893532402f811e8877457494182db2469109661f8c4308a22c921dfd161077d108ea0e80b70c6e44b413a91b6883f0a9c169441d8ad20e52191c32304d1105654583cf1875101656183cf1a21100e5758d61079e3612200c67b0351057e0af81b287f344c485b82d923c50fbe1d78cec87db381c16f82d9247d069608f8f03028a21920d0c1a5034200b21f4c0d718550f9e11c88a287cb10ec9f343df84ba2bb21eec4fb189d0eee1b7823904763fca1c9c06b00ce06c21c5c1430c0656da0c7c037031d0e0e02381b88703081c899437f8b561d641e3919e86231474188884d09c619040d9437d8b5a03bc1be82f10bbd0df69f885ad063a02c419e8e8104d2466432f8af285f70bf417d833d06f702c40d8436fa26e488c11e8fca832b04640ca81b081030204461436d81024f8a013c081004d0d9e040889686c7020452743618102382a1a7c0811c210d2e0408e28869302046e0433f8102)))) (q (q (ReplayFast.packedGroup 6 0x2184013826d27e24ee42d680ab0d6a13ec7018e8106224c7a35ad2fd07bd05a627d816887bf0ab41ef967c8a7314e499946a1858a4c6a343c551004d0f7e1ef868704da009c156865f0bae03542c9833902be03ec15489208d0f035401383df055a09b4342c30901a6032c2c9833909f64ec444f93a9058a05d43b343df81aa0f7a227c2530fc90f7e342826d004e0ab42ee80c70cd21d7c25985a71a5e113c0228b8917a6530c0f28ba907be1bb4b4582a916a233942288ce2889f1a141368027055a177406386690ebe09f422781610dd9113e0c1844f2d151a16156802704da04bc97593a30ce70854579463f800a2f1221cd2eb098e11d2156c4392a620ab231ac6d70d9e36ea099c119026618b2156c2ad0873009c21bc24702450ab61368307004e10dc0f380d5086e09b418380c7004e090c6bc82ad08721bb2156c619055a09e631a827916e518d60aa81591621176627a84f9150245c2294c4fd0d360bca283c4fd05d2189225dc16316e510e637e92ea886f0ea413fc26d060e031c2ee41e789f61524655869f05e5071e28d8d28812b06cc0e3871e80db1c845bb4027812a009c049806d012a009c13f85e10fca094c0de8bd30f564a4c0f3879684ff0ea4036c095004e01b4049426f8c6a06ba036c26f004e0254036826d17a6530c5d4900904ce098c267831d281609fc21b876b06520a5421c44378bc209be013806d012a2e24a618dab2cfa59e413786b50a1610dc008802f00921cb42ef8b1b0bb2179212fc41f04bd10de013809517522f4c1dcc865023d0e1e31c866a84e329b46744145885e0512013c26d060e031c2ef8026830b1f7c4324027860e009a0b4c34f0b39009e013806d239605a2013c027030a09c4804806d04da30ac0d78d8726ae0cac1dc87d284e343042e38a7e834715ac3c8416980da59a2013c09504e205a408c8185004e080c31f88d3066e0e0c3ca8908804f061404a8271010e05a413680c70916046403684bb0c7e45842c2833707061bb4013967b23ad009e08c848b016e111c35081b3086610dc1c38027162a068c28386d719e62e7a283cba3029e302225dc32b2a3d09c604a804504da09c221ac0cb02f105a613680d5067210d40b483c9ab5e12ca0b4c095030a09b403680c7060205a431f8241023210d4259839f07660e9428389dd10e60f240d8813b083d10d604a811906520614136806d018e0c040b4863f008a161406584351336291446989091492318c4bb443590e605e40d8416982320114101812f02d24bac05581b30362133c26b81790c910f2643981b1064a1b0c342868109c610d429441c98d0e59da0c2c1c907920cdc195830103090f2603681c9012a4b5c6d5806d0392182c1e4826d0fce031c3c78e3e879309b40e4809504f70114138d34f0975072635481c884bf34b412f847b04e23352137c72904de09ec81542b988e21c720e4c3a904da031c3c7806d023e03ac6d588851a59061604a807100da0f243f386790c8205ac15c82c920a61e143c0872b0eee1e2c0c282e1039219ca1b6c045269e0db221cc6df029e2ec421c47ab812a01b413681190706547c3cbc06d0c7e1bb421c82a916b6053c5ef4795829e1bb23c7c2e9294d176635a8c1f047608d413890fe812b01b43c788ad012a09b42ec472d8e5a09bc13d90288f230c7c13246b58d6a09bc13d90308deb34dc37a8d148f1f048c06a80950bc2048c04a8593012a01b4144826d005b0ce4a2780cb01a6518c34885df02420c943ef80ed040a00b23c4d4630d220c0435282488ef3053415cc2b915ae0aac66d42b985720ab4559467384de0c3a320d2390f1d182eb4782b9055a2afa04ac06d0ef22a54180806d0ef22a54320806d0ef22a541808094879359ac15c82ad14ad025603687790ce62a5419580950792182a33cc7890f21182e036826d0492553c80443c98ce6122c3bc806d152a19cc18387e704da031c34f824904165544352860b03c20f24a82467380da1de454a830104da0ce40368779152a19cc33c4791acd6053c96346738ef201b454a830704da19cc19c4679812a01b41249009063a0c7c352467384da32ac063806d152a0254124820b05ce19e418e86728f1f2b2c1558cd08f130ae41568b368ef7122434447798246025604a806d060259f204ac3a5012918fe1df96230b86171c13791da8c17182c31f82ab19fe33448118b5a8c170ae41568ab914ae408c5584279829e2f62114cd891a72345c0a68d86812b01b41368279152a092404a87d70ef208a410f860b0d3e0cdc31186ec8c1701b413c8a95049209b43bc82290fae0c1c04a8cab0dda182c19486228ef300449a783928ed72c7459847698726088213cc27900da59f213cc06d04921da413c458588de16123b4d4630cbb1a84352427980da0924aa8826d060e08aca31812105ce1a9415b84c509a232ac31283bf169a09f413680ff01aa0ce418d888502c209e456080330cb91d9e361831b05fd1a9610f82e68b6b559c169427d90fe09f47c643758d4206ca15bd19f099e0b9a036c06d056e0dd4136809327ee529406385b50606521a15bc2b70d4a16b42c985da8d4b01b435242b7a79601b4215837500da09b407793f7294a4c2436386c5018e16d46d6933f0606094443381bd259e1bb4b4582b70c311d9606e81b28ec709b43ae869f0542) (ReplayFast.packedGroup 6 0xd2400285bb01fe17749d191292256444c05683be80a74bf41a4806d000a03fc029842717c210dc1cd85dd17220f7a21bc42702ea15046ba937900224ad42138d7529b24bf40368be100a6001407f83de884f014c2138437069200142dd80ff23fe46f4056839f241110de0ba92fd0a8209b40368349015611d2213c053000a4842029c17525fa0d2403680ff084e4b0c9bc801b00a60044a6c8be104ee1504136800508723ec48b9822f256a29f48d8442786920e7c13b81750a7a09b40368349000a16ec07f85dd25fa4e8c27483bf236a076c9b8917287bf47cc7e4918707b313e4117964e815b0ebc1ec80ad16c90dc6885915307e2455a0edcf4b075e076a0bac349074a01b41b893f1084e05d400283df22690fc62ad83f087bf0d240ba83df06e200146329113220215642ee82c50b560e7c89583f109d2536456243f181460ebcac18f4a82eb05d41b893f100da109a0bac17507e20dc403680ff16c6001419e918709f201541178c472af6185ca94922482eb0dc49f8817502560bc20bac37105e20d24036889f16c6177408c8045298610ac0ba8b52885701b418443f186e24fc403683f1084f14749b843f18b760dc49f883df07e2109c07f8277000a45cc19e8055045e29f2213c37105e10fc613b800501fe04ac8b9833d00864d143cc879b0dba1f241ed83d9094e0eb4a6c84e9260e10642c243df877e0dc6036834915e609b497e92ea867b001419e42658ad609921b6c56b03650d26036826d02462ecc1a4854125fa530c23a434984da2ecc036934b02462bccb22431d8122530c129831d04c50cf61a491f285e3001456e425f9a3e09920c2c4b30b0e0974236406d860e0bc403693f10f12097c1d482f128c6150c12f806d04da319406980d5067a0ce419285dd040a0614090433d89160cf21a4c00514e10cf60a084710ebd0bc612f82471691097e091808904be01b413682471e061a44178811f0bbe1aa42d4855d091a0ce419282050b1e0b32178c06d048e1a447818089010e097c18085df18e6086c36382f1040a0c942c989e313ce261c0a689a685e3047c075811105e10c460a082f188e209f600287e884c313ac27391f284bf01b45d9417f8a121434285837722f501b60bf83a900d905fe091826d00da158c12093b9233e047a036c06d2772090c2f0406d84da01b49d185dc80db10dc2f0402789e62d5a002c26d004e097c002806d02fe2a541ef826106062b343b1426184da009c002806d09f617fa0bfc06d004e0014136830703cd01b6036802704c2001427d825f115a4f6c98280f71a0501b600280270bae13ec12f801704da151c29f817f05e21aa413e848d08da01b419c42f1804e09c62a3847082ff09840138243260a05fc2a384b304e10a960bd81e30eb109c613886ae84c3001401385d704be005c27d856304da0a9405882f1015e341c19e825d1d020cac3a08329018e0a5c13082bf02fe0c24123846f15922bd41a742a5800a158c13680b1004e13ec12f80172966467c0d1801b004607a406e825d0bf50a6616293b084fb0014013825f002e14c20bfc3a90009031e0f1858105490016063800504be10aa002c34906220014063802704da16b429e90090606347c6838214825f09a4578851d1a3d0016063825f004e09b41a483110cd21f5c002875f0dda0c0c1b6827d030619c49ed930501ee3422002c26d04be009c334865f0cca005c055812f042a00142d8885105320a6c327842729e20c0c18b832b002200542258605096605fc1f88492869f19dc57243498622009c06392fd0aa10c46063825f1159031e18380c68557120ca0942a987e238aa13fc3ab09062e2a063c0c7055609fc12f848b0e15031e01382a904da031c12182a1025e3a4412f827f2a921bf4179864f09fa0ca419586230c763062155c2a904fe097c01382431a860aac38642ad862e0b4426b864e84c3098418b80dd05fd0aae136825f0552031c0138243054a03ccaa482a11a8609fc37e95050c9e0c5c19585070e1d0aa6183826d04be09fc154900905560cdc19581af04c6078c00981b90cf21b7a155c25f0fce09b406380270c16141c39842a984be09fc3f3826d06021f5c32082a90dda19e419b83290ef2182a154c26d04be1f5c3f392eb2a3e131c26b83290656189433c860b0c263062138c25f05560aa422d82708553097c15442ab84be29741558b5085532b941558ce484bf009c13682ad04be0aa41ef82e589f6197c1a7859d0d3e0b142a642a985520ab41728027062203bc136825f0c7e38c415243118622009c13690090552097c15681a30d690b96188930906220aa4013826d0236197c075900905731dd419e42a984be0ab4343425f84be0ab4136837c84bf009c29c84fb0bae097c18880270a720aa42c9848d19f20ae2154c0270a7213ec2eb82a904bf0ab4188812304da3c0c0138ba917a6530c23a83030cca0a5412f42a98622009c29c8123055a2e2461585d70ade4ec45e98519058a164c33682a905ca12cc241846d06921112154c71d05522d446748bd506e233aa38ecb25176a311c624837186e21b5c9e0453986220ab413681230bba530c3ba8a7287bf14e43e842cd89c60b34432431184da009c15683df06221c7431f93f7025e085238ec0c71d2203bc0638309054a4fdc17e833c8d6b18fc10a431187be)) (q (ReplayFast.packedGroup 6 0x44a48959101225a16461f891128a0f42b489382d923bd113e85b913105be487a1bed1f5224e0b7c85641db8fca2f4c0d48252805b2f4c0ed402b805a035c01542cd967e3faa015c37d089e1644615802b0a5a0b3417f85070bb918ee146863904d5164601680d70b2118e618b828c8b23113c015802d05ea4ee4193802d0b220a32311c2ed0881182e4f18c63118117fe22388088bf713cc5eb45e5ab86512c9704591985616442ee45d1a2f608bc8944487890e2fea2d1c5a317ed00ae166802a8b4b1bd46c245a39b0a2de468a8a691a6d143eaa882488a1305e422042cd859a091c1be44958df6176c2d38019032d121e5f58bfd029a2f92242cd8b28f22fea0dbc02d01ae06da227c595005900ae015830888531644146402b80562ea41be402b805a00ac55b437d956e00b2015d409005a2f4ca6182cd08ee19942a0865f00561b142eb883d0e6a38ac23c89790c090c963568538805700ac01642cda83e00b20ded37929b2506a06ec2910e65025632181b2805b00b40de82430bc2090414c402d81ba06f412382cd06020cac19b8547012a00b409180b7167a31e45e1919719090c4e0a3850e859b03740de85430a7e091c9dc802d02460484a5c833901ca034c975894d0599037606e824903790c4666c82ce841b2cf464d8c792c62325a06ec5e107524ee40de820d012a1784044808701ba00b407f811f18e603aca59944f0b12177c2d4818d129e11b466583f51791083618381bd805a037460a41859936323c1068c9082cb16b4400412f86360b4206ec185037a0594097822b1982037436385a90b5a0c44259848526e22b1423687a905fd0c46115818501ba16b42d48165012a4dc42388256841b185c9bb4185837a0594097822b041a12cca068485030a2e3c5cb846d0f5235620c2c5df0bba4aac5d48185067d08360de822b041a530c5e987e504a60cac19b8487035108360de832b045604bc0b2837d17a602546158d6f0d8e2e3c5cb82ff25b60b54a698b631c7506f60b2802d01ba16a40c685ab037a08342598123073e2b1464d8c9d191e56bc214420d837a059404a80dd0b5616b42d4812f0456518c9b8815b0042095a0dec22b17a603740de8e9d02ca189c016818d167a326c64e848d0c262f0c0a790bc837b08ac09780dd0d8e08343f2844f2c7e06f418c8338841b04bc06e822b17522f4ca6181650d8e16b45c78b97012a16ac016818d18563c0c08f82ff052a2194024820d0bae2d8c00f82d506520eac715802108f242dca4684ba841b037411581650b5a2e3c04a84710d5903760b2822b0bbe0374091820d0bb9095e2408ad281bb17742ef80dd0a3a08ac0b293b081bb177411585df02ca2bcc5d48bd3025e13ec9d880dd058a083461582ff0ece0c4a106c0d50d09079611f823b1f35076e18d831282cb0c0c097c22b06120594115802d025e07942a0853d0cd219944a681db041a063424082a717a63a741f6420d8456460c898921f045e0b6c16f8fc523c642dca618bd3116a0a520f2c5e10b2608ac09781650d5a199c2ef802d031a4ee464e8c7918da3244106861b2311076e4a6849482cb111c259802d03b504be10087cb27e216b497e8e0327964aac0b2812e83b7324412b8c96839319ec0d94095805a5752036c21f0445014e01e879d0cfd00b6029806d04da02541888303005a080c10285930d22072419c83251752518a0e4c0fb040a080c036800506521c6c48c891d059209348d7402d80a6164c04a805304da16249e581c90242048c8cf802c8393014c18885a309a25024036850929862f4ca2881e503920e9c02483b8839309b404a805306224f2c6d5833900da13449b881db0cce17e425981c90925076e136809500a60c449e58dab06721a44181806d0b760ea400280ff1e060c949858793073a076c61e41a598560692284c06d00a60c442d184d1012a4f2c9b8858904da502418185bb01fe0354a4a848d233e51441ce834903b7108c002850903b6444c89480ad225516165da8b251892352462145399892308c6178c3b186a310c61f86d30b4a58e21a4cb25189230bc6218c3d02d625020edc23103b609d41a4905883b7473c0ed91cc8a33316c59a845118c10c4604a805304da0c442c985df263e048c9d1802d81aa00b21aac4eb1eb20d52283c5ad171d0c4602983a9062110e6823842ba26e09d48df4311812a014c2c9944f00da09b4a618ba9085610e42d68b8f107a1dd45878339091a0c4221cc5df012b014c04a82998752048a04ac29900a6175c27d806d04da025421c80d50b120ce45d481658c72057a04ac2990a7a014c2eb84fb00da00147818c2b06065024a618bd3175219a4332865f042a056c23b82950886104404a83d702c90a6614c80d500a6141c14c4509a2fa45ec05691728a0f09b40368684894f47ec906918323720fc49024475909e3eea14cc0530bae01b40918c2b08724d2c095847506520a64361855f2cca0a9c3bd44758532048c9a5812b087230ac036826d06721d9c184429980a601b414c444b800a40e48938275236110e62c9805380a6178221bc005280e4402213c0430a1a109a1a4c34920d1109e11885e482eb13b40ba4021804211ba0bac03502e90f7e11b85d0869340840ed906082eb08f480f405382ea14f402985dd0b562e94562405386920e7c02992fd04da) (q (ReplayFast.packedGroup 6 0x53c0aa870b06662fc2139d0b7243641048f7913105be053c1f1921f04e641ba1a8d0ad20f642e4ad8879b0dc20b5c84640c5800a1544184873b21e64354062908286970b9438f432591720c9caaf42e597660a3422642c390820ba2149c5650dd10a4620f82cf064e0632139c26d0e65070e2108b72832309b438e412b88f21112073c397005902e60328e092bba0d2c6d94073896631cc02c835080c7053c0c440598aca15a41f2405388f21e4a016c0631752024c5e983b90092047c06f94c31e060a5435a80532aee00b45c48c0b269601c41d58073221a01642468dab000a308c073968b0522428a02cd10d000a111c5928c451876310c07385a10db207cc02c942c80e72ea40498bd3077201241d5934b0d6a02e40c8406381261ad40299577005a2e2400280630256120c246848b164a31145da8c49187a3104b4585c903d601ca095cc0b088e2da419a83330b09018e5d4809317a60ee4024934b0d6a014cabb802d0756018c05c812a80c72ea40498bd30772012435a80532aee00b40c894dd00c50646049934b00a6542c0bfc30308e104aead780628173122ca0580b9064e32aa02cc0591d1d039e8848b03231d02e624586ed2815018e05c810d183d00b60498ba929862f4c07f8f0326960ee414a802f009200b490190b300c636ac1d54063a07e44b421191b70ab615dc16c82df061647845c09212805b2ea40498bd3077201241d58ba901262f4c1dc80491e06094c61588cb29860a549a58053005a192c18186672a160df403b8dab02fe039c031871b08ca2b641aa402d9752024c5e983b9009200bc78182531856232ca6182952696014c18486a92b5e36ac0168b1f06fa0d643cc87a5110a1902016c8b100c62e9410d802d1ab1039e31f837d1caa1e6436e87a50d0a1daa062c23b1605030e16b80bf89da572205cc0051b52369460f865328e101de3b1913280c75774aa285b307650176149933f04a1014e259809308920eac02e852b012630ac0298063171202146058f030d6a01c42b7934b023e0c0c09580eb0cca197c1728dab064e0cd41998ba917a62b3414a841f036619b41ff84bb02c60dc403b82c3056202fc67a40778a3202e4368869310a6215c39387830e72030c03b8c33177629a461c40c396562c8c2558b2080ef114403b8bb88173317405c8b30817f11440f985cb19dd02e62288d251b6a301c5348d4680bb018c5c48bd31752024c6158053010a302c00280ff0d6a01749a5830307721c2c017833506660c9c29c83251b4a307c6d4809d01821c242d187a301ce0d5a031c3ab00c6014c0498f031752530c5e98acd06060a5420f80918cca055a031c05d00a6192c03191ef2082460c90d803d0a1a13ac1ac879b0dc21ab429b406380ba014c0498c2b1e061ad40318c0b010a10945d494c317a60eac3758b5f0dea070c1ac877d0f321b749a582951b561dac31f814f040e0312031c3ab0126014c0328063185602441d995dd1b66548433540918a3e065caa295211b65018e36383b304e50176049805326960c0ca85405381263c0c029804904a60242029c6b50126014c5c4805d1816154400280630d5a311461d8c431afa0f34581925480c71cec184405d8d6a01749cf84fb07550176031809300a62e246158bd301221494023934b28162e3ca8584d10c8a34a41d5833f294e22149c1928d24ca43dc83892830976053c06140538126014c6d084770092302c05c86df241a44c482091fb240a1ab48c181f9007602741a283af00ba3d2c49287af0772049400740b99c02014e35a85510756024c07f86b500a6050489891ef2082486c90286ad2306010c2138e55013a253c28687a30f36064438486e10d52487c05f936d05be184c05c8b291669014e0498c2b01fe1ad403188b1181602440238525241a47bc8209205216e1df404e814f02aa014a292c5ff0e7614923bdc63905a91b7e36f83088ef315ac2b386cc8eeb42cc16f92128ed742bc8588f4b21191d8e85c82df24451cce3518b0882af0c4c0ab43238ad60c8a398c08508991cb671b94b68e574e0c0b146f580861bd2394c4cf098e1532155c11f01d60aaa390c1b31af2385238dc71b0f251306318816b09811c7e820921d243647ec90686ad0fba44c238ec8b91765087610e83aa8e37551c1b3842d07fd1c36a718bf68b3b13242ce46eb8dd647c2385c00518da4d8c60a46f5807a402a376c48326a6087a375d1790462449a36fcda10e751b166e18cc28d6b00ac04946afa17244cc16c91e48d0f456491882d921bd1a1616f86670c8103160e1835916061e8c5c687092a66031404e91b48aeb1f4c2ba44e9800a13a2298c00514e90ab614282ac856f0a5c15b41b7836e14c2061c03d018519ee0028d5c8cf30014a9b46018c161fca141c00505050af600282bc85830014160412f8c0204ba31ac6d50c69022e0db808a8cdf001433740b1850e02c20dbc1b7002d182e430801683b307ac0ec41118c16044215ac6d529cd045e15a81168187001406143e389d60f8a2aec2810dd50b1e2ae82c68cef001458b4641a4164ddc5b291be831b00140c644a7a43644c48f7842723050dc613e8641094e0dc4581822d23160b6c8d4467184ce09f22c8d129220216448954643800a41ec85d82811ff519068e49251232649241f8925486e344741b8915c8c7f) (ReplayFast.packedGroup 6 0x9b41438327066611f4334865f06060c1c0b0834907ba2b342a681cb00a2095c10a80e926a6071c1c28aed08fe02d223ec5510c4e2214115814108e211f2242c233045a3e62212cb0306f90c463348470856b08e4581418b8516048c0c58335064e0ccc15a842506060c443138161160a0bd42e5442583160ccc19a8327056a0cd4193833306221094582805d85a217f402e43bb877645bcae38fa0884b0ccc18481610b96199c259435794ba2bac5688ac314d229da188ca8b188a31245da8c35187a1b440f6830c85cf056486d8b0321110ad6183830104920a7424382e70966111cad795fd056a055c087819a85cf0c04124829d096656bcafe870e853b55a41b1829d06210ad652e8aeb158625dc574418b8516048c0c5422185ce09220c5c333064e0cd4143818b2a0a4f641ab855b160a2f8415a830304410ad6184834f0a8a1cec15a4357860e12c20c5c56f084a062c1818565164a31246178bb514d230d20c5c34f0b9215140c5848508b60d5a212c301060e1c5424385a5084a2164242405d91ce04bc02e95688b9736bc0ab45458b962b92258c301069e050415a8d1517ee2de457f8d82856b0f4c6c48d872d5a2fe20c5c1f50a8a161425887fb0ffa0ad4393871100f253440c481d70316532a1abcb7b06ae0aec2e745cb988636045bc8d8300f214bc15d8fc6856b2dec5928357056a2df22e4cc49188e310c8398bb48a1f0c0428745b386022c322d1c61b1891168644285768b3b171c5734599806e01047bb459185ea55a207cc3c5078603e459d4577a26e2c0c8fa438da7b2149c3008cc9053d08861118221043e0e349a9456d85ea055a2b4c0e907f115967f3912d241e08f47e04561910a487a1e6c3bb1f4208fc8b743cb9b1236141e68d6084432f84110880100ce0f2a2adca8b188a0f4c62145458c6a1b4c36c8dbe8a73004ca974525885a0fda28ccaeb1b120f446b0451596c201e4561451196e630f403c8ade88fb45ac581926488d32c0c916445985a221041b144018d861b1c04a435986b215fa00dc223043e19f411182210ed2087c00d801d0801115e00d8e808843108460a444f803a545a1bdc0af06f5113600a956084df467c13740a7814e51f21fac3f502b60ddc00d81a8889306342ee4437907a177210dc469043611120fbc55703ed0aa60158017055220f21b6c36d0c9d0d6696c8358884f07b4532442596261c54b4b8b6684bb071c271825d0c450fde17683f683872b7c6b383cf1aa903a607481c28847155c19840a599520292210ca8b017a2ed220fcc450af2312220ecc3d164a1164623441b80e60b4a20ac41518850ffe20d85151ae20f3c57043fd858a138a1f1c51d18a10ece27d93a8872b2c94621845718790e1e27f81ca86e33f247c782811ec501f601b807c86af2dec2978b7c86ab15e43688c9486a30e4ca014085a5521514042431d81de467a14ac07305a90a46169930b1bd5094e2d783c2843b232410e82d905be47120edc3ab08fa10720dfc4d70b39065691b82d922bd054e3be814f0e19024680082d92095018617b8319036101162db8c4c805b06fc0d84021805a1f940308093008a065401680930fca094c048802109660464a6186670606239c0ab802b01ae0a443854091805a024c06b802d01261f94129802b008a57bc0a9870b005a1f9412980210606239c048866702ad024601687e504a6008418188e7012200b43f2825300420c0c47383f9005a1f9403280610042021412980452bde054c18e844d084a2d7c103839f0b21008604982950042024c015802d008a2f4ca61818d11221c2a010c02d0fca024c12994c301aa008425984832b5e076c1a5c31902ad00861a58309005a1f940328020869700b43f2806501260114af783090056154439d86ad216e0354b454323a13e41ec13b90ba85cb10dc8c342c38d360b12155c4c527790a5606b802c85274d4c0d94291831a0f9419182a2843b335489141bb982a326c2978c98827f0014aed412b8376094a073cc2500e704fc09d81b080b30c9c2884053862e2eca016c0e700e61ad4049934b025600b408f80eb00a601640c68c7305220e5423e82150aa1014e0168093269601cc08f80eb00b204ac5c4800500a61ad41498c1d043a3732149c07301264d2c095811f01d631cc029910d2a16502c18182f5098a133c26883fd02c218a438742918aca15a410a874484e715ec15d8618843b0014581915f2026588c3609150825701cc049811f01d64d2c07f805323d600b481f803d225a04ac38487a31ca904ae81f857100b2559445c91b6818b2dcc0a78bf08033006424940b9843a0a32039c39d00590166146856d1179014e01686b501262ea4a618bd31e0630ac9a583b9052a232c02480b92aee0314325830300e6198433380592a161df4234839509121c340a78053171204aa029c05306a103166158f0311960c24238846d0c8e0a4c1ce82aa8173024c5d48bd318563c0c46594c3052a4d2c01686b509660314181950b064a02e4042827305220b0c33283ed073a0b92161d34b064a30ac78188cb0e160cd414685610b320e1c161862a84e709cc3328157089e107c56682e484e709cc16195a9069509ce0cb841f02ad02e670c80b8818b024c6158f0311961ad4259877d17522f4c1dc804929860a549a580ff0aa205041398b89018a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9c5578aad14aa05b4229862f0d9e184c0f59666852f02c4010802b000a356c0cd40c78162063414b85df0ac6063418180050b76142c27d80c70eca33ec3b386c8852f0634058802106060a841d982bf0606001459380f788e20792058c18d000a32ac34c8a9b01620a8c9ec875d054203dc18187d100420a5c5848fe72b76124cb5485ca852f1a6454d80b10eba00840028a87183a4f6460b83d118420c0c3f08b090c26356c7f440b18042158c46280b1160a1952058ccab0d322a6c14b933f016206c234cc02105310b1e06a82c68cab001460a42ff89fa198c17f93cc8c6f58d422d865485ff1a6417f43f787ee18da34bcd07053606ca2c3c4c9098a4a621fec4fd0d2e161c2eb82ff85d20ff20ced125111a45da0bec22b06120ca458282ff0c8e05f46ac92db29a6146c2a88b632762067496188b285ff28442368256833b067417f4485890a4c72360c07900423f12356c02102410b1e010812283cf0b1c46241cd81ae079a082c1050d825834356880c820b05c44068257039a04142fe46c183ca2032359c1b305f20d8a352c03b252d1a4e01a885c8cbb2ba405e8bfa8c93326455083d3192d19068f28fb9047a4492308cd5b03763f1a2ecd5d1023603bc0d745b58eaa2fea292c2fd0c910fc66f98d56830b048c0c280d502c1099e0028c98844315ac13341e781e2350c2da4185830a0cac110848b06020c1c0158d1d05a211c40a083ec830b0c1c55b82210056079c0918301156e08841218307045600ac07f86fd074a518c6608121263e1764465919f151206f40c284b30a4a00142088610830b3304a3188cb074a176406a839f01fe111c2388483030a001430883f10f2506160c28641234a51cc87590a921fa42745cd90888c832dcc6578cb118f625dc5e346118c820bc2110c2210245054e01581528437198410d45b581565182110c30128c60924110931f0cb90a2e26284c90b690886110824905ea4c7c07c42218c2200ac1458cab06024c7c110461181fe4c7c28783a50d25025634f80948aef18442bb4167800a059a349c157000a066c0ab878d006e1a4a320c6410679059e0158c791936325c59e816719311a4e0cd8d8f1b362ef46078c2c85ff0a5417f468d993a31e40a68c848a4b00ac5b8820c87e3149444292012312482c8df83f124251a161a28057209119f6002820c8443518c1104485890a2f32336c6b30ca10de608f80eb11790d9e1b383788cd700146484653976a2fec2978bf88c8b15643224385870a30f2047c08f248a45c416c90fc8bb317649344649970a06ca322c4ef2b311906b0d84e880fb00dca7b807c8c6b3fa47cc82db1f9d188e3118c42859b361c5fc8a971b01079655e81e5059918ae7ce8ff28c5351ac98487688c47360c2978d808b9b48548fe85cd240d109e0f5842688eb11d44278f93045a3e922e7d1eb0b9e4832300cc0d2265009674d802488673dec2198fca812b162c04a45fda43e478c16d91308be731dc5df8c6b0d1a31c22f4caa514de2a745578aad18de29522e9d6271959173e20790b28b933fbc7e882db1f35169633293be8a8b3fa483681092425147e0ab81d50e1d14662ca800c84b708ec11f8f76846b08d412d40679c8e019a15bc1e1056d135626a86fa8537159c14d4137840a04da285c01700562592258c017005624c21b5c34506d5124e6ff8aa315520f44650447d86523a0218dc31b23110946324825085370a6c8cf445180e60b3a219c2df1f1d0f165fb8bf308a22c4a07cc12f11ce1a92067c3c717c203e2033c3c3078a019c06743dda4260d5e16f912c8637423416f910085cf46fc8c4920107e2482a143cfb1204e042c8db422987460032028cfcb199a484a006c051001a05c6123802081bb0f740ab400d80a200842cd800d060e189a006c301060e01441148171048208ac006859b04da0a4c1458287064e0ccc639845901fe1684387878d1b1e366c10e85c70a1603745bd94cb0ba63fda149c33302c108a6028859b04da0d041808015064e0ccc1678a15060208ac2d0870f1b1e171c114417180a209042cd8d43050e529414f805f29220d041808327002a0b3c6c7870f02ae171ca5f85191a2e053469c4015802a05c2046c2f9063606ca040d1f1218644ca006c051001a2e9430e8080801b0144010830700a20034040859b011a10cc23e82e728a20c9c241829285cf0a2c639408d8c3a5772040c0510682166c3138051004208ac2cd826d0b420144032808d008e0084115859b04da0ccc1808327110a121c1ab82e701022dca23ec47100190fce11585a0810335ac2438d1310be34d2006c08100a2003430e8ba4801b020428f8051174a16dc2f4802104560d04259826d001a0504406408188fa01442cd84b301ae3c0c010808907d21754639808101d651445e0862d0a4611041f98333092511f60288021060e0144032859b08fa529c15585f30bee0ddc1bc844108ff078c70e447d80a20084032808d002a011c18084b3028225e41f643dd864e0b421c6d0d705b248a21c2cd690a5e35aa006cb89174a350c00640819196020203dc03500f5062e0c5955085e7090c0e5418ba7b20e3429384c52d2901460c583850cd2166c02884fb0a920c9c179848326a50e162598050838f44dc8c4822f1f9501461d4812300a102d65b28fb080a3062c00b859b09f6) (ReplayFast.packedGroup 6 0x1df40b686e3159211bc044808700e21c340a981eb02de216c30381370b8e075419a82cc826f42dc2fe86bb026d050e01594b707e200849e4860b011209046bc86c70286008c06583b882870084044862d15da05e42388667088a050c9588156870f3f1c085920e85db2de41e08a5c852f2b9c67382af188908c658282491829031e85e8231018e4222118d089217a08e411d8452818f001422b9089074612bc06381711f1243ac27f82ed05e6427485e8055021e0a5a063c0c7074a4012063c0c71f12422402490fb070e08ac11895ef21390e1e875838721c243ec84484ed094a42f21c3c39921fa43ec844843b21f643ac2de908909da2f8c6f2855c818f42f4063810f21d5031e87d8387200a0e9c87e85bf000a031c1768ae6870f43ec05b810900e20bb487581230b390bb61c38f89217a0bb487e83d121b60f9c84443d1a17a0bb487e83d1200a0e1c7c490890d7a0e5c87043d1a1120e1c7c490bd0472001417684af006a4a5c3a6881f21fa16ec1e892e121c10f461e8839b21b50f461c38f89217a0bb41f390fc85db42f4176822b070e3e24119823f213a43ec28e83d101150bb685e800505da401484483a708af2c0c86d42ed8b2a0e1c7c4802b05d90e1e22b845d070e401486d90bd02e243ec84484ed21d61784252839921c111760b8838721b60e9c2f0438788ae42241c38b0288af05c487d843b2111045611e8057006a1a4c94b8bd708ba04540f887490daa4cec6b944539f1205c487d443d8b7a127a21dc23b21790eb61158020870f001485e42eda17a0014a6d42c182162f5a15ec27d0c02193421c41b7875206dc0b0808b0a8e0a9e2468470836f06dc2eb82c105d20af42eb81b7054e0ba424685930b2a151c01583010bd2389428f42c184e2022a15ec005054e055a15ad4dd02c2123cad042a58d1a326a0b4c6c70bae05a2143c02507f5099607786ac849b02bc34b4163815e0a6c1108214818700ec140953917c5029611880c281171654259839d0116175c27d802b002e06dc2c482ed014a1004152843c814b175c04581b705d20a9c1ce853f0a8e00ac0528e6302c6001456485fc82c72c9c26f843a8117165401580930752058c045851d0056005c2c48875056a07a436185d7049a4c341329065142109966e382c0849b16242c9868909120ce20b1c58903d2175c5b1868102c61b2418182bc82c70ea42c481e90d02175c17482ed0746164c0158265067209340e28162849b34d46488adf19c20934002828683d313ec015801703d20b14449854e8583095c54542bd9a12115c1f142a58a360294152825c856b0ad428d808a856b146c27d854f056a135c2eb802b002e197c27d82ed04ba11fc0bd42b58bae146c1ce80a48547141410842a184860e1a14bc00504722f5a122c4fd2af904d63269190817f140463e8ca70d9a2c22041d145017e010c01d922d209e020c1d39244810702fc8a28135248613b4041918d0a1a08c491d85bd0a6a205c40f91450076413c021922d026a490c91d91e9000a3d7415140bf8106463409a92430a1a4514118923b23d2001405f8e608293042c1ec4135810646340a48fd500aa4514117923b026a48b427c8245298d04d6a9d8134848b043c8f44149829211dc9164149810646348a28e550f461d4433791e8826b04d40b88fd4826b04d48668083231a451411780550292091491641498106463402a9145045e433491d839724660e941d1904f248a042c1408148848b13e40aa8126826b47a4041918d228a00141168135218648b209ad0cd02e2020c8c69145045a001491d8fd5021e01541cb92330292413c1d392450aae04d20a4c347007e07e404e84a30e021c0c36d86f10291020e0419243228a13b48f4823b052e48b400284730e9e1e8412280ff056a561415042b58106490c8a291e904760a5c916800508e61d3c3d08ec11fa90a5e15a9245048a47a491d810d052d0ad6122914523d2020c921823b000a0af415a922f24760434ac8904f0f4e0a8a15ac2bd24760b04919914523d2020c921823b000a3d7440e82b510450b0612291e9247604341cd904e857b45148f48083248608ec27680052a4e48b2122c24502fa3f5215ac7a50ea2149cb0e83ad000d09160388245010606148a2924323d200145de922f1e561d2c370874d103e1dcc11d82b5248a4ab425c8678856b001455082b5051e143a15ac2c10b7608a2122d1450106490c8f48005177a48bc795874d0ee608ec5f0828f0579020e8f482b5209e09140418fd4876716ec2a84245848a008215ac2b5074a48b215ac24323d200847ea8005056a451208ac4ed047a045479541518e0e4bc2041d145000a08e423481510766491408491450472001404186f30e0a128c1cc923282a30ecc9228109228a08e40028151074648b21e8c669276105468a284f92186422c0a881ab02c243321d9c109228a08e4002803509e630443a78707018200245eb435989e20d62151c39b24650a866ce90cc852f0e9c82741d5800a51a20bec2410041051e5f1855d0e9612e429940c78056035c64c408d816200ac0c68005060600843c7808d160a0bd46ad862b047634ac7d0408d80420c0c0c680c705ea05f40468338818f13ec063818d06061e3c0108147275205f20a3c005178602c40158021052e051c96786bb280651f42428d5903aa)) (q (ReplayFast.packedGroup 6 0x3f047e481fd1ad206f40b18d6683fb00ac7e092c302c6070a0dec3d30af22b7c06b8c9082eb048c56f856f1f82058c6b381c307a64b0c6b44163891a2fc45b995fd029e3dea09ccfc1091604e401594631982232c56d41399ace2b7c0e183d31ad2164c9614125aa3a3e1207ed0b90796031a076c22b052e0aec55a40d38456008458240ad8eb61d4c11a40a38746146204fc1bb0ca602f421084290cb901fe00680be809b10643474037805601341368037063a03bc0b186fc809b00dc0028119016e01348969135226616f407580ef01da09b404f824b000a03c401580a3050609243b08c2914b2312a026c00500fa07e407580ef023203b41368037013e0c742aa88b904c6092c30680f1005603fc0268dd71f923f1c7e08fbf0b7a0d1c18b80a31f7209247d18c29189614349ce94410762204c40c88170eda1d0c3e7881f0bde17ac1ed857d0da6203a03ec4f309da4882026c26d006e0c742678005023203bc03e80ad009a015c02a91ff230e143c1bc404d800a00dc03e80ad242200d407580ef023203b4136809f01fe01fc02686ee815b03bc13680eb04c6001408c80ff015a0c5c05191e122fe08dc16c80fd23d6562c85940ad8b7a03ac07780ed04da027c01580a304923112051c0ef01d60884078802b014501f607580ef04da00dc1318005062e01f2051c525056d027e11595cb160901f6a9886ae809b1b7401a826d006e0c7426780ef1172001407880ff047a01fc37986f9103e206c02692092b1222cc8ff404d847a00d4136831d09ae131c2aa80ef01da046407580ff0b7a0f7c25a857d0c960014136868b0c2618940c295cb231100de002811901de03fc05b83bf05e2028c03e8531009a2f842748057006e00d411e84ed02ea01fc2e285bd0dde383436e9589241239541cd833c806f046417880a301de01345f084e900ae0d1410083bf00fa14c4002802b01fe44d488985bd09ce07f4056912b0736034c19e8865006e20bc6738125013e1e62026c11905e20efc03e85310146001401580ff160a0b940fd850d00aa06f489a911314fa16f427392e30ab20cf449984b107be204c026874310ca00cc83d8f33027244942f8912e837b015428680ff006a13b403f86ef0df21d4c40d8f27017614da03ec0a302320bc41df800501e203bc0f080ff06a20b9402a807d037a13a41cd863f006a08bc03f86ef0dba3d2c8da8277241101f608c82f1014603bc0f0835105ca01540fd800501da03c401580ff067a0d0c01b80d3058e01f41ec875f226a444c3349379268a1c5c274879910ca144c3a981250db6093ca2b821680fb03bc0f08351000a03fc03e816108b90b9600282e480fb18540c1840f000a01f410380552201117683d83d92119028e115811905e20efc00280ef01fe034c23485310492080443281250a1e13a402b845d067a0e6c23781f9006a13b4342901f0b7a46f4051920888d3046417880ed01e203fc23483a5067911be1df800501e203bc89a9113225611bc12181bd0c7d11be07f85310b7a02b428784e888d308ac002845d00ae4de4274445d94fa531c27c913488af4114085921088a717e4602444596e601e4b43443f8212043c835443d8a8a042c08790468877177c21ac669011510ae3b88a76885314bc573411d868a04721b5c3af0aae0daa11bc055046e531a09dc02b059e239c22c813b11951066355866c87e310647bd847707e1106620c84ff07e1106620c83f1a1720fc483d4427819e541220cc22b0832072c9934419874608ac99393a90cca4bf41fac56d0f950f2e85b864d079642b420684c909ca41ec02195b10f321e8c3cd86dd0df21b8416b908d21660fd40be82f51ef608f4aca90af03160c5c75143f58c0e055a1e5d07b07960fc6115823d07a300847bd43cb8a0642ec83d8397074a42c4859843d1ff50f062fc8572877337ac96882d286f309949b8437789e24b82191c6c70bd90c16182802085cf07bc2134133805604ca154c4d107e9016619980588513076c6de421b8b560aa20edc5df036e17720eac327085106be02792b083231b4460a81d3192a310c2418c4082871b543688d8a826f2b7c6b28c911ada32545f84133a0ce08a42b1919f0512047a059c021156d025604a802101120754059813700561cbc5b8814302f2054c08c80d5026600840d888730671054e0c883aa826702cc0158b71000a04dc01080890e5e05e40a1809501720cdc195802302a606bc5d98133064502560108089026e00ac183872f0172086c2c58597012a10045d281da843702cc0a1802b0042022439780b9004652cc5b88005060e2c541208cab079602fca28861308560b9c1d09046812b165c04a4143816600ac5b88005026e1064077860f0285076e011847115d907561af84cd009204dc0bc81372a1a0d7c262945103aa570431e8141087e009429d83ec83ab0d7c26294512a1a0124059813702e200ac5e584452a220084182930b1b1e07540ab4179886a30aa05cc4bd077102ce010830700420904059808901ae30ac09b847106be582426284c728a2110c3638d7906f102ce010808701ae30ac09b80b902de146414687350166076c10d847082df110421f852306ed02e606b8519017104de0108307159200ac58a877d00e20fc43718137066e2b6c4428683258a533209bc02b00420c1c58a83f10c5e) (q (ReplayFast.packedGroup 6 0x449bc8173000e04240868571021640f4805903b075e07e427980571aaa357c1218cf9203a10f4289860906d5042608781092c7a07dc82f410d821a042c90184232259043681e84232015001e0eb821b0aae04340038f630aba3e3a086cf6d0aba3e62003c10d000e3d8210dcf6b1fc204347df4173848e3d7c0db822b0b7605cc0eb82250aae086c7ca855d1ed10896123854701723efa10dc4db1ec20fbc7cc4173848e3d7c2a3822b0b7602e40b99129207647dc14084f30bc905ce02b8173225640f414085fa82e7155c0b9903f0aba44b20aed53b048e150c2a381b7045616ec1d282330546057411292b508da3d7c00980b9085a076c7e4921123fe086c0b9920882bb057405c8fc8854702e485d42338a8e06dc238848b017207449124225836e00ac108921708162b7a108c5470171057621f8456825706dc9614047808e5244095815c83bb113494941d7800a0dc2078c26d01e252043af41d18a8e189a0c0c2bb07a607d436b807908b6296ca6093310d7e075c0e88180830f08e411990768297087c112411ba3ce44d416c90ba8003000408d41038002040a09fc0010e7d04f600081dc8263000438c40f1838241ba04ec3572165019e0338248812f144405a4065888e1cc4593403d8232092201dc123023e03c404a4029800a10e2007c18d0bbe022c224400389fa0ba42714001801e00040018cd30b81000e014846b0002019401d84fd0a36198c2a486b7036e16ec007860d0996001415b81308003000c2548097007a00a423584d90aa60844000809d097e10b41fd82d909b900f609e859f005200ec01e806508d612fc333842d08d9019600184a8807b000c254800f005200ec032846b09b21f9415a824100021834270803d0fb219ba09ec03b027a54342e0413d801e00ec1518dde813b10246ca88388053136404e813f027a052c6f8851b007613f40148097081e19946ec854f000a061a0a5c029012e103c0c1814a827f04f40148097081e0b1c0c18dd1027e376209ec13d09b10b1e0148097081e010424d84972be206ba09ec1710052025c207813d0aa5027600182c71bc600a404b840f1cda05c404e8f04858f000c0148097081e0104007849b092e060c22f87eb0f3e0d6c27883a91e11025e04b85c0842354c400741878456430a0a5c49b092e57c4ad8413d827e183204ec13f1d6d000e04e8097001e17042658003026102761d4800e8007127424d84f108c6000c3d283690f325a4a04bc03b0a0a0844007403d88123642007c00f005357f4000400f801e027426584f1012e12fc2698499005211ac20782f1058e130a014c09d099600a42a9803d095200ec04b84bf001e17dc1a9842d2ade0eaa01ec4d3001e00f417040298076025c25f800f09fa00a4207846b0cc61a9ca9f4029807613f404b84bf09a6003c04e84cb09e217dc24e849905e2130c600956f005204f46c6838f0b5e100427182ff0a36110a04ec03b012e12fc2fb809d0aa619949ac409d801e13ac269839d030e130a04bc4d3001e10246c887d50dca1ed43cf8f0705ca132a03ac6a30116175c331878e8073189415585f502f616ac0d9400f85c6134c2e08001007200ec24e83970746130c2658347013a025c3dd87090ea2543426c859f03f20a045f1954319da052c03a800e85c700eca9585c0835f13ac1ad403b807612b426981af05c612fc18785c108261964000430f80760e9426942e3880e0b8a0d7c03b09a606bc171c3a50b8106be25682e3099613bc01d84d309b2010c1ad87990f4a118c098c39f098500ee25682e309960c3c25f84d90076170409881af098504c6277849d02620bc201dc3970076130a163c4791ac906be16d82c6807712741c487bb0e120c3c25f803b05020b7caa181af00010c3e18785c106260e5c2614313893a0e243db86e507d604c426c430f807a0d720d7c1ab035d04c6277828102610b86170934485c70e8c2e082e3095a13d40c383a909a50bc604b87b11ecd07a60db81e885cb025c171c39d09850b869778da2858f354426e42b788c61ee41bb429f800a08e494b400789e6170c087810d1ed63da42ab83af0afe207441187a50ea2001c94b411b829e30dc34a8c308173365c0ed404b99c203bc02580b9060e099207dc3930e6d012e19780470096046a05cc0fb16b20adc14f80ef263e047c01080890c4e03bc06a80b9234a01cc0028312853f0cd419b91a506560cd4077848b024203bc0be814108e20a7ca67813320dd0ade5ac82970cd6122c0a08471216d0a5e3138283910a031a0c2c02b02e206142a8426b862e1aca127c2d90105092e288819a846f0dec683423585ea04ba110cadf192202f45f841ad988e31243118b25035a216432941ad8c460ca461a81ad042f0ccc60a41ad98922c940f98a9f083e119a08ac1ad193101f683d90af21723dec03e811483fb078c5ae41bd86f609aa0d6c0bd17f105d656f8d691a6a35941da8ce082c707ac7b841398d421a6c2d24137829e0b2482982c903261e143c087390eee1e2c0d682e305c21dbc18740f3a58203cc34b40b5816a3f2409c8174816b04dc0158adf1f8216542c48c9107520e8c1ce8f631f763efc05e867f17e21e6424687a51ace070c1e7837f016904de7e08d690752048c56f83d31ace120c2b783a3091612346b686d1001a04da09cc1391ada) (ReplayFast.packedGroup 6 0x30540028003193201640c6830906560062001c00500062f0c133818d00b20c242488019811a1772001c005167a006c00c802d000600bc0d58063055e00149618d210ade164c2f9406380b2001401780651559000e002850b00360064016802f00c6000c032cb391551000e03c8059005a00bc010830900ca2bcc238818d0902147417a80030b9101960c685de80c70b9c0178059031a00145568c8d197e329403c80e303260cec032816b02da320465b86471a92018c663872503924c841f08cba805f111c259800500b22c9a00cc005168e001400d8aab03da322c0c980590fc22a6c0d580791a42328c0718019197a1b14249802e80330014645833b031a12cc223801900cb04c4b0b402f8dae053c998402d8356122c19c401b8042048c05b800500562d1c0f58c8b03260cec0d5818d0d5a037c089801982d605b463f8cb50c8e0dd419c4013803208ac0108b050cd212cc115802100322c1432f801b005a04a4009824d03c619a412b80590cca071c0358215025e0674036802f0a360b7416d806520f62ecc01b87d680db1ca417581e309fe0974074406b8456008458281290a2e2eb4017c22b00422c1433482570cca071c23a8343163e00bc0ce81ff0bce0b6c7c79101222644d45f385590f321e8439e811d041e44a45628514805f4c2c1dc80e88027004c00dc01904560084582866900b200bc259801a805f08ac0108b050cd2022c2ee401b960a150401580250909004e00c822b00422c1433482570cca197c02c864b024212cc242801b0e5a01ac0099461005e08ac0108b05038e04a4324841b040e055c89287d7009e179c5d9847503ce1034345883680d708ac3968021160a12142598121005a04a4324841b02ae1f5c0dc8bb306522fd2016c1e709f62f1419f401b8456008400c8b05090a19a42598814803308ac016801b0652006402c80b0805b04bc47380fa803308ac00d832b00da00641c980d88033199c32d832904020c840d381b3043e16c42598018803708ac02c829d003602a40ab822b092200b43198756805b03b4035802c81db124406cc633044d02a61158059038a006e14e82010672006c05480b182c2055a054c65b0d96187c310885080db088c3b4819f00d90166058805904560c0c06c872d0151036621d92c2816301642db85ab015303b402c822b00425a0a042c0050ba50166058822b010a135402c80d323320c0c1114059810a150401580170162135411583030cbe03640b293751a1216043ab821507c6057c68f801d07ae15ac02c80a881b302140588449010a02c497e80b1010a0a4c19986650cbe19a4181854100561354115802104ae05742ee84b3090a169c09f80d9021e4c2c08283c5029e0e9425d410f8336043c0c18a5c827f0a3445e832500264ad41d54085827e0ccc0b081510cca08ac0949577060600840ad815d26ea072c28e8d09054202142c3801d0e560994125415d830e3ddc1168f7882b704fc1998619045604fc19980210562056c98f827882b70544332822b2aee00842599505090a072c2c3870e82a304fc199822b004205440ad8273024b096c092415b81a60c0c09f822b0042035c314415382aa367a0a8c293027f0c0c1158021000a04fc7f38665090a4dd40e5931f0b0e356c31a413f860606341158021000a2dc425986670cd20f94afe812f0b9502c61158021000a04fc0a8818d0162054c5b884b30cc20cfa0a9cfe7090a13ec1794151845204fe2ca818d087504ae08584f30d4a2f5c3a7800902a1044ea2f813e809b1b440898843009a194442a86b90f0d044e368882b10a60ef2084cc91017a2b7a02dcc4518922a2c0c88bb4804b16ac2d485a7021a1054069854f0cd2199412b8109038e044c02d95d7004a3ef41ff8fc2821b001c12441098b56065c0038415038e016c2e881970b56001c20a81c700b616a42d3810922020b6c8bb95d7004a0ffc8c04109832e16ac0038415038e016c2eb85a90d8e08bc084817b07fe44ba084c5ab082a08bc5488017107a178c0e3913509de144c0fd836b225616b430181572a1e213c41783250f32444c2ac811c80b7095c02d8475081a070a079d3cd09fa0ff421b400180022eda054c25f04d1016e2d5805a81432b2439d80a10bfd001e2a380f3000e12cc05c80a881e708442a380f30282001c25941058056005c0bd8509072205ec22081e307a903ce0798007036e48742dd822b22620e94820855d0aae0e5c90240f3800e42dc0db921d23de44c408280f320dd041627c80070b7608ac75490c30e9a104440f95c503a103ce0039131036e09b433b83f901560c5c156826305f2086407940f186020ab2054c0070a8606dc01580a901e2543c08240f181e241ba054c5470281020e4428d131a6a0b2404140a7800a489413b91be80af00d454140078a8606dc29f802b002e09c496181db0a5a319441e8483091a122c0e8800706e610b40ad82a906321812003c22b036e151c0038271258602e497e848b03a2015c1cf86ff04e2151c05c8007045606dc96192fd0906122c0e88057091a00ac08485a10152077c136844d014e0d2c0d44109817208ac96192fd0916015c246802b021209b4431844d06c211b494984310f25042605c83f280af054c13f828d1922326c2bb8c9c800f04ac0ae953b048e150c2a381b7045616ec1d28397256a)))) (q (q (ReplayFast.packedGroup 6 0x116c3608c4881d7361432583d301f63124180871480ff0b3c059845080eb0e8c351807f00160e7403a8d932a42548c333843b28aa16a44ef817b01d5011e00a8046822316fc133410f89e62d5206cc51b01b102b62ac8679015a2072017c663005e0b0c15541059ff6411c209903881c32dac11f823b1f3d026e20a820709bd0226055809b011247c4045844b0cd234aa044c0ab013613d40828d2b01c2001c04440e19a5602ac044808b059605c40708289021e3d8c805901d045e314a087c10f222645cc0a48fb0821f09d41ce863e820b02ac015843b0bae410c8dd8105012602241c38aa0820b4b343d1875104560824899409b813647d2055c003031a315c055409b8056411c8df8b1f2446026c00380290126063c7e540ff80c20b4a07dc52f030103ce0028bc280af00d414f40438086015a077c037068102ce01580b2813f00843084089800a1802042c187264d013624581be805b31140778037005a024c592804d0aa2000c30880890656021461a408981123122026c02d01fe0132044c0370af2016a016c02d01e6000c199968a805b00dc044802d01f6027c07fc491091a06b207dc00309662a7c85b87d7208103ce20e855124362c940aa83848113154407980030112486a079c3330aa210740b090f2811312cc54f402d866a0ccc0164085809a194c0a78085088e0c2c19c8c451652122c3114085809a0c9c19a83331892194c0a781eb186a0224623404d804215440268fc701de000a026c0ef009a00dc6ad80030aa20e02026cb25188e00dc622808501de000c0264085806e311436a84470ab6021435c8657108e1ffcb1a8c42810b00dc2ad8c45088e00dc9898085152618dc52d861300060cd454c4085988618dc042861300060cd4624404d9ab6122c624841f0c260132077c02106660cd407980ef006e03ec2bd8153088903ee0b0829681e7058431383850ca6056414140ef82c2189c01b85511f8e3fcc7c2827318a503ae2e6921a81d3541400540e38ab6515420a40d78ab6002a06ac595000503461938335090d032e30c81530af646946b28bf106aa35b2059c5ad0b56577a00dd1a5003502ae05c8002807b000c180867c807700dc0018005060e0c04324820c806f00ac01b803d01660c0406880d70c3a2adc1f485d500763c0c9a5817d064e12cc241845901460c9c0758333158e0a340ea886501c61c8204ac14f02d618c4164967502c5022633a8417276d00f601b803d01120c04059408986660c9c19a8b590276189c0b0870e807b00dc18380b2806f00dc01e83070606021e0098c14807b00dc01e8089010e01c4010822b0602025464b8d2b01fe12441958bc303de2cf463c8c9b026e321204acc97167a31e42608c9a811300ac68e81850a524f32043c037007a2c9c0438c15060209241058167006e00f4593808908e244c2044c037007a2c9c0438c15011203fc2388fc5177a47ec98f850e811311c490d4087805608ac58281e5000606ec184913305ea190435782db056a0dba01ec0370916123425995fd234a568469580c6806f021c01e8133011200dc3564089810e008401e800504da574498485d904de0c5c19595fd01121de40ab40899bf6055a043c03d0406001413683070016021c08f8123007630ac11b824d05360224259848d02c211b4135842f0349021e002800b060e00f4099820304da00dc055812102fa021c04481cd1d42068404a81b1096605e4236409d85b23dea01ec03d013a2ecc01b8120813b00f414c40738ada0c6a01ec02102e20c1c04e8bb300e605f401e80d5070614c4002800b0602046c0ab85bd0c0e0f245d980d5005636045bd8d8717f2345cb3086d703e6053c2c64073840a01ca04ec005001602741d4803a813b09b4015873309160ea4442802880e7032c039404989e6051a020c04904b24b5c088401f9b062fec0e98d86801744b404e921300161414afe90b3078203ea005c00b2bfa007a005d5fd216644b407d95fd225a47ac07785cf2166010490781af0f361b84005809d242617e40be917f01a60b5c861864b04da4d6435383bf0ae237ecb19400babfa42cc8f5804101de173c04e9213241a3f040c180f3241e20e4275912d0aca1e8c00595f705b2430c37c81ab22fe4784353826d01d20bd419c8317031503ce077920d2bfa42cc7e081830b9e47ac04e9213225a57dc16c917f23c217e410084fd0cca090c079939e813b57f404e404f809e5172037c06f04a903ee16c91e081df57f489695af0ee9007e00f90b281c313ec07040e981d23f02076c48b08e1007e1ee912d05b24784353801e81d355b48fc40e382c205141fb40df81a6109c2b240d989f60192062c153018901ce316811900e502de31380188163160c74540a98086166201fc041007e584a046c4cf098e0192042c1f514b501b618a806b858a0192030c061052901962a780070a91018e27f8b2d28021522025d3cb01164bf2017c245000e1ada016c62718a6006e0b080c68033186c06340038006016432a40038032006c0018655057616ec0c680050aa2034c52a93f701de0bec184401b963a000a00cc019000619542dd801b0fc2185c042401b8042000c32a82b10096055400d95fd0249006e1d980028033006400186550b76154401083cc803306341848655000616ec09c80d305fa1b2c3134003800a) (q (ReplayFast.packedGroup 6 0x1641848b6300ca018405a40b78112000c199968b0226031a059c08b0112000ca0f81e303c2022c0448003001a0cd419380b106660d442ee852d016602dc02c866909660e542c240b796c60bbc18440b5843a1e34047855901520d62058c08b0143003497e408b8112022c050830300590286044808b00062a2c1938c35185e0ccc5da8b2502d60282045c08900b20c2405882bb011502c60028c990112311402c83271a720cd46c48d870d9e2b9c1998bf903da0c346b440ab866a3622051c33317f1022e181800515420c9c5688ae715d21b5452e808b066a0ccc5758a770c2619d40ec8ade8117064c0cc8a7709122b8a044c30701720c040458005060e0224193832b0652326c63c8bc3193a57544bb4089860e0c0404580ab014607ac0448d3b1a72342c36a863102d631d469a40898156028c0f580b1066a0224050816b1a32345c68d86d5061a344a058c0051542326c42f8c788157001424883330549028e06880f28117001459e8301064e0c1c04540a1829e040a045cb7d066a1b9a044cac315d22b440a68aea81070bdc073407586023092034d135244a0b7c85d4067803a05dc0b7406589fe0192025c04b0a99018ea9e8deb059d00660aa801880b70c9c9a1404d8012030201fc03f20f901067bf82d91f9900a62418b4e800300046b38adf1ad20f4c014804106560c9c026805b234a32c411080c880b735a40148adf00820cac19381d3009b300c98a8bc280832fc41818d6916e601341e9805b1a8a343419a816b190e045c020405b9ad20f4c36c8b7303263a0a026c3d31e2a1fec39383031b8a34340a7816b069a01061838c3680530ccc0148041060e30f2020cb730456016403c809301690006246800080530c1c1818013151900065f88b73029e0c1c0b08001151a0164020400186060c1c0b08b7300520104001832700010106183851107a100a602c802580f20f42007c01318890036014800d001e123405184910082548c0558024808300a4153800e80530c1c020400f801a1654007401f82a60a0a007c00d0b260034020801f005615bc183830103b602e42d5800b295e100c03386130d9e003c31884471905007e1d4800d0082076c0c6800727960c1c18096a926ae007c003830726ae4f2c6c9802b021a4b5c15c88850052006a00fc0f902ad003600f80370452122c05f83a300820034183830100b601341d4888500c6058429c832908fa00a41524063891a054c063404d801a016c0208307009a0c040318161254a0ca404140638082003402d8307091a120c044405b8916164c00fc041060e11c400f404180c6122c020806300ea01a434c856f091a0c0c009805a80eb0104114807500822c22044c0cb050501d60208699012615440168885077501b683d823d217101a6114804180d20ea41d180630b2a000c24685890d3212cc15f95fd2b5e01b40f481a3008101b600180d30842041461e406980c6123415f81610b2a12cc00195af07e9018e03482290006018c005406980c603540054063873a018a033c4051a29018e03180670d3201a420a80d3116201b42c785890d221d0434c809306121cec07b406d80ce1a64034841501a6018c007817f0f9501a6033945500c7018c033c0672aee003a033c08b086a11c2031c6990ab65414069839d019d010656680410e52154400688c50d3a0852020c595011613ec566806d001614ac03a869f0752022201ec68b016d00e60ac8bb4801f12cc01b800f060e0c0c01c83a30a32000c00980d68073003c181859500260c1c01b808b000612cc071402582821582007c01f0b2a003c04580390966163c2c985bb008200940be8062804b003c0458037002e073c26893cb0d22364c2ef800b007a009443185b30295010600f8595001e022c01c8037002e163c0e784d12796177c25983292862002c2d584df1b2616ec02080638282129a020c5270b22028413e81c107f100e600f8595001e002c01b808b0bbe16ac25994af09be005c2c781cf09a24f2c6c985890b260e9c020803d065250c413e82bd159254fc01c4041a5ae0104338403d807a038c06981e50a424cfc2ff403d8492143c0508068803f00dc259801f0b3600ec074803d0732018a01ec4b3006e007c248859b007600f408c814117e20424820403d896600dc00f84910b3600ec0748597002e0e8443187db007a037c1808066807b347406c8252803f007c25983a30a320e7408c8489007a0ca400280e9078e05d200fc0a3003d01a66e3834e80c7018c03483010162019e07483c7023e019a034c0370042037a00fc0bf2bfa12cc01e8005006e03a400f8ca700d1007e259811d007a0014005803701fa0bb4002834f003e053c07585b5076d00f601b8649007a002a034c4b3073a001408e80370eb20f1c1e1806901ea52cc08f87db069e0af400f411f8a1e037a00dcd2b0035047604588c502d2157c10a808c823357f408c40df81be038a08cc5190d5212cc1ce8037002e04640df811d26b210440028b270c92389a08ec4b3060e03bc18181e701be0d2208cc4b30116163c00785df039e10442d585a90bee17e4a9184a10ad1044e2d18c3c81c7038c005407f80fe0d8a075c0eb01f700dc57540eb81f603ac6c440fb9b0a03ec08983010c961c52089c3cf03b616ac6b040fb989203ec00182af19d6165497e40fb9b0a) (ReplayFast.packedGroup 6 0x190a02dcb7f00b6111c02e84b31b09016e0318d3d00c2016c02e8d8501f601642468bfd064e053c64e8f7b017a02e47b1405b801a01746c280bf091a2ff4065832700b6053c3218c9c80c701746c28063004203bc24683011b162ff404a8d1a80c735b4030800702aa0624391877f00c60c041818c4929ca362a031c30b00c201746c28d1b059212ac8298d771b1611940318fd080c301e407d81f1000e0c041838d1b1b16050c318816b18ea35b202ec0fb000e0f4c0574013a7b2004a007c00d0022002c00385bd2bfa56bc03b4007800e003a000c0070001014e0038c4480a3001c088402d800e00b2025c00701bd010e003809e807b001c68e403b800e0bca01bc00701ad00d60038128804b00345a680d3252e1d243a990c3049202047dd9179004a0292019c2df001100c62de8010804f001c01d4019800e55da004c0192446002401383ad0775009e003800d002231142de800a801344dc0ab8009004e47d200cc00923ea055c89b8019004f08ac0068011036a411c0138b028033001cabb800d226e055c00491f5018e487c20880311f96060c00c95f70aea029c03982ac806310448fa82b3231256c43cc86dd0062001c2a88129060a024a018d21f24021ac414392188033001c0048411243e44dc0ab8b1f23ea031c038818317fe430c3cf80b70fd6147403785870716152c90080b3243100260188477226e003400c800b00120e948234027801a03c40534009801a44dc01381571f96031c0858009045602dc2b6805d06160c5c054400985022f8c061908b0e9e00240a786f700f500c60058007001a004401a9222803f18e400f4029800e154200fc2f500b9004e00380e8802357f40089221003244d2008d0bb0022489416f91348023004c2958b6d226a007c8f98b0304da046c2fc801100523a8c1b2832901a900a685d80131f9200cc00f826123e636743cc87530a56461c124959d004b02ec7934011804a007c0098fc9208a014c0088ea3230d009685d801f23e644d400980e105be48947e486152b5e487200fd13521760b7c912811b0d4e114a00cd0bb19f20062009c0132a1a01a2009c0210456004c034401985be4892009d13523e6004c861811b0bf209b400a80e300a60b52009d0bb23e6102490b840f243a005401494dc802314340808107021600c402a81fb1d8a09848f9834326ba20bc6cc81270daa1e643a98f27042605aca4b882b10621e0c09e9053025a0262003c0b119f2004405780190006004c00f8007004a026a008c0b119f2001c199803d004a004c00f801100b202bc06480a300a1004e05883030032016429e854119f219a40258013064e01fc07283330022003445e86bb02ad004e0128303003e006400980cf015d007e0588037091a122c2598043003e006404b4037896619a405840118032008400c8b49002219a41848037169200440218cf900b215b201bc0f501e600645a480110cd22d8c0578cf9016a01641628025006e033c07580e70c26071a01bc46d0906356454281fd00c1004605080d100322d24a01801d0022016467c939725f600da068c4b3015e00941d28019019e2d2467c8059038e095c23a840d01a1025e010809681eb003429640f3801a3192076c00d0ef5027e2a8809e812f016404b40a9907646fa04dc09b01ce03ac30991368147039c30980ea808719a4021407996fe312403c80fa80875aa4238403f8152010c01f4037806e028a075c0370805016e01b805a800300dc0004047806e011a04dc037013503a601b80e881cf00dca5740e3806e09ea04bc037012d037e01b864881b300dc745409f806e027a00ac0370029035e01b855a81ab00dc22640d1806e070a067c0370829033601b9398819700dc50a40c9806e0d3a060c0371ab502fe01b92d6817300dc3eb404d8c9e159c1b640358b7a003a015c4b90661005e01a810b009a0b02003c335000e33e400b800d233202d42ed8bb306562cba00bc00d000e33e433d8017092257540b091a501da42da00bc00719f200ac00b800d0cce1252003c0b109160c4419a95fd000e000c0108491001a02d401580a3018a3fec32190bb07e241ec7bd812b015d02d619a80b4816f071c21982df010902d6058848b062200ac248800700420e9467c800d08920774051c411012d00f600c86b4804b00349614019800e02c2007c00f004a2fe2007c03715ce00646c08d6909220ccc6c4800f019a361a012c0191b0235a40d58159004a361c22a93af016a0b32012c03715ce01641838b7b02c200946224019803200f41998bf9006e0cd4193830315ce03146c48d39175e345a01ec019001f0c0c183800e803335a402c8d870c2e122c6c48627014600645fc8159006e00f457387d7022a411a00cc0a31932122c3138d891b0e35a430b800d16f600640e08574816b064c7eb40b38c961182055c5052955028e24180ab1af6028c6c3880316f5007e313801e816300342f040af80b2002a049c2d30522113a045c4f7021d02260ca90e680cb055c02cc03701160224001941f00ca0034058808900060c9c142805903c602bc0de81d5286e19ca02cc0650112000c1428335064e02c467c8093066657f405b805906122d8c0468061037a066c2c0842b0472061c0a7957f08f50196006808b0112000c04985bb000a0cd405995fd0bc2177467c85a9016e))) (q (ReplayFast.packedGroup 5 0x340098015004a00ac00f80050456004c581838c805733e43c6808f07ce066a012c01302ae33e43574017abfa009c00f800d000a004c357801d005613cc00b80570e9a0e6c40f80890e8e1a1a00bc00d003e009c01580050456005c012402b8026424200bc027003a004c2798be30e9e1c1c00b8088804b004c048401fabfa007cafe8025060e4d5c017401f801a0014115801f000a005401f961d0e961b843a787a100263b0428387130b7e00ac956402f89da00340098015006a023c1f6819b02ae031c09a8056803f2c0c00f4025abfa003411583a52b5e001400a8f5f2c3a1d3440f8013006a023c0ab80c70b7e0b6c7fe80490c2612da00fc013002a010200ec013002a4e52009c013074a004c00e80250156007c030401d8026013c0128013004e005400f80030039007e012801e805b00ec14e40258026009c00a8301060e0924002829d06560c9c194801a803f004c013801f005900762198077047a003a009d5fd005e33e4009801d008652aa00ec013000a00bc67c80330bf200343038015007e016401b8c252a6a04bc148801d0e6e0d9c11880d3004a01f41968038806f0bd40164013805e003467c80330bf20054124823507160d9417a8ea3062e004ca55828b27b2019c01b401399f200541248365003a0bd41c580050bf2181c36683b90b72011402c807d018a123400940438b0e00b201dc327008500de02686a7055617e487c801504920c0411a825101f100cead7802f800a005402c837d086600cc581806d0456005402c8033086602142c3803a802b011c017950d005e0e8c01383ad011600546c78157011e01442df8053048200d406382db211e00dc7fe8285015a087201bc005075a1a94024874d0c2636da01ac2df049d005601780d900be00541af84c901fd00be017804700b200141d68b030a0d00be00a83ad001e01d402383ad000a0164212401f801a007a016c0d3001f00bc007802c805f001460a8035005e00dc621805b176a5a5c1938c34806b001410b402f800a0cd460a4027804e00bc2594027804e54ec67c8035005200f4180805901b900d667c83070606016401a80dc805f018c1d2802f2a7613fc00680190cd20a3401e806b063e0c04168806480c700bc0028669004e122ca9d80591a560022013c0050096009c005405d819a311a021c05d00860174030c303000a021a02ec30706520cac002801a8087000c021401b8c4e006a007c4b300b219a40074043800a010a026c1e3010500c62e38030800b00340028011009a016c2bc8006809b12440628491000a09b4006960300221a9c02e80d520f6055c13b8323213e0c5c026405d801a) (q (ReplayFast.packedGroup 3 0x2c1158247048601640068027000209b4012802b00120c6c0088433002e104ca7c80db050a053c00e8bfb0c26191200bc001001a023401e8027004a00ac00b800902ae007c96a805501da18e43cc802305a21d4c01795ce8003002c67c95fd0001002e02c800d000e004c018800a80030c1c02c802d004e00642088000805b0c1c02c8157006e003c01680d2805f0a3c31d4013802644ca015c013224d0096009907a803f004c7c7401d8026444a00bc01322010056025820c802757f400b801f19f2004c11c823b0039004e00f8cf9002600540128641047a027200fc013002a055c11c8c9e802f003cafe8017003e) (ReplayFast.packedGroup 2 0x3000e00040028008800f122c001c003000a0c041838006801312340054003800a000c0108009003d001e00380148017001c00d4003800e000a004c0c1000f016400080090052004c003800b003e0034297805c801b0024007400b80420026afe800b19f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35553 : (runProg 6 (evenMask 217) (s35553,get4 s35553 0) p35553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h76 h82 h88 h90 h92 h94 h96 h100 h102 h104 h106 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z6898,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R Z7538 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2138,(R Z5176 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2956 113),Z6032,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3982,(R (R Z7046 u82 82) u104 104),(R Z165 u36 36)⟩,⟨Z1095,Z4765,(R Z7825 u104 104),Z1095⟩,⟨Z2347,Z5350,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6224 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,Z4168,(R (R Z7174 u82 82) u88 88),Z354⟩,⟨(R u96 (R u92 Z1425 92) 96),Z4898,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u113 Z2572 113),Z5504,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z6580,Z3372,Z3372⟩⟩,⟨⟨Z569,Z4356,(R Z7314 u88 88),Z569⟩,⟨Z1886,(R (R Z5029 u76 76) u106 106),Z1886,Z1886⟩,⟨(R Z2777 u38 38),(R (R Z5783 u36 36) u100 100),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3574,(R Z6741 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,Z6929,(R u65 Z27 65)⟩,⟨Z964,Z4678,(R Z7564 u88 88),Z964⟩,⟨Z2198,Z5207,Z2198,Z2198⟩,⟨Z3002,Z6084,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z212 1),Z4042,Z7069,(R u1 Z212 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4789 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5393,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z6292,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4214 u36 36) u100 100),(R Z7200 u82 82),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u94 Z1483 94),(R Z4924 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2633 113),(R Z5636 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z6627,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z656 79),Z4464,(R Z7381 u104 104),(R u79 Z656 79)⟩,⟨(R u102 Z1960 102),(R Z5050 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),(R Z5846 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z6763 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z6954 u88 88),(R u1 Z44 1)⟩,⟨(R u92 Z1004 92),Z4718,Z7630,(R u92 Z1004 92)⟩,⟨Z2238,(R (R Z5272 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6132,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7098,(R Z270 u38 38)⟩,⟨Z1205,Z4826,Z1205,Z1205⟩,⟨(R u49 Z2519 49),Z5414,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3247 63),(R Z6380 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4256,(R Z7224 u82 82),(R u65 Z450 65)⟩,⟨Z1659,(R (R Z4945 u76 76) u106 106),Z1659,Z1659⟩,⟨Z2684,(R Z5690 u106 106),Z2684,Z2684⟩,⟨Z3463,Z6664,Z3463,Z3463⟩⟩,⟨⟨(R u94 Z714 94),Z4506,(R Z7416 u104 104),(R u94 Z714 94)⟩,⟨Z2022,Z5075,Z2022,Z2022⟩,⟨Z2874,Z5874,Z2874,Z2874⟩,⟨Z3684,(R (R Z6799 u88 88) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,Z7013,(R u65 Z116 65)⟩,⟨Z1064,(R (R Z4744 u76 76) u106 106),Z7758,Z1064⟩,⟨(R Z2266 u36 36),Z5309,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u92 Z3107 92),(R Z6176 u82 82),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z308 15),Z4124,Z7151,(R u15 Z308 15)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z4862 u36 36) u100 100),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2539 113),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,Z6539,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4298,(R (R Z7276 u82 82) u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1765,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R Z6714 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4580 u36 36) u100 100),(R (R Z7494 u88 88) u104 104),(R u79 Z748 79)⟩,⟨Z2086,Z5100,Z2086,Z2086⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z5992,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,⟨Z3716,(R Z6856 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z6902 u82 82),(R u1 Z8 1)⟩,⟨Z887,(R Z4656 u106 106),(R Z7544 u88 88),Z887⟩,⟨Z2145,Z5187,Z2145,Z2145⟩,⟨Z2968,Z6044,Z2968,Z2968⟩⟩,⟨⟨Z179,Z4002,(R Z7052 u82 82),Z179⟩,⟨Z1112,Z4769,Z7836,Z1112⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5359,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3175,(R Z6232 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z365,Z4178,(R (R Z7181 u82 82) u104 104),Z365⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),Z4902,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨Z2594,Z5508,Z2594,Z2594⟩,⟨Z3380,Z6595,Z3380,Z3380⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4432 u36 36) u100 100),(R Z7319 u88 88),(R Z589 u28 28)⟩,⟨(R Z1894 u38 38),(R (R Z5036 u76 76) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z5787 u36 36) u100 100),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3589,Z6747,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z6936,(R u65 Z31 65)⟩,⟨Z969,Z4690,Z7594,Z969⟩,⟨Z2212,Z5219,Z2212,Z2212⟩,⟨(R (R Z3015 u90 90) u106 106),Z6099,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u76 76),Z7081,(R u65 Z225 65)⟩,⟨Z1183,Z4795,Z1183,Z1183⟩,⟨(R Z2475 u46 46),(R Z5397 u106 106),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z6316,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4228 u106 106),(R (R Z7206 u82 82) u88 88),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z4930 u76 76) u106 106),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2645,Z5647,Z2645,Z2645⟩,⟨Z3436,(R Z6635 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z669,(R (R Z4476 u36 36) u100 100),Z7391,Z669⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5054 u76 76),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u127 Z2837 127),(R Z5851 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,Z6774,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z6964 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4726,Z7736,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2243,(R (R Z5276 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3068,Z6140,Z3068,Z3068⟩⟩,⟨⟨Z275,(R Z4098 u76 76),Z7104,Z275⟩,⟨(R u26 Z1236 26),Z4834,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2527 113),Z5431,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6399 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4268,(R Z7252 u82 82),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4950 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z5700,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3488,Z6672,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4558 u36 36) u100 100),Z7448,(R u15 Z726 15)⟩,⟨(R Z2028 u104 104),Z5082,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2879,Z5942,Z2879,Z2879⟩,⟨Z3690,(R Z6804 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R Z7019 u104 104),(R u65 Z127 65)⟩,⟨Z1074,(R Z4749 u76 76),Z7768,Z1074⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5314,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u92 Z3117 92),(R Z6195 u82 82),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R Z7156 u104 104),(R u15 Z320 15)⟩,⟨Z1355,(R (R Z4866 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R (R Z5471 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6548,Z3326,Z3326⟩⟩,⟨⟨Z512,Z4306,(R Z7285 u82 82),Z512⟩,⟨(R Z1787 u36 36),(R Z4994 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z6722,Z3540,Z3540⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4588 u36 36) u100 100),(R Z7500 u88 88),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2102,Z5124,Z2102,Z2102⟩,⟨(R u49 Z2926 49),(R Z6003 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3726,(R Z6868 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R Z6908 u82 82),(R u65 Z19 65)⟩,⟨Z938,(R Z4665 u106 106),(R (R Z7550 u88 88) u104 104),Z938⟩,⟨Z2152,Z5191,Z2152,Z2152⟩,⟨Z2977,Z6063,Z2977,Z2977⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4022 u106 106),Z7058,(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,Z4779,Z1130,Z1130⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6260,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z373,Z4186,(R Z7187 u82 82),Z373⟩,⟨(R Z1469 u30 30),(R Z4906 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2609 49),(R (R Z5609 u36 36) u100 100),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,(R Z6603 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z619 15),(R Z4444 u106 106),Z7356,(R u15 Z619 15)⟩,⟨(R u102 Z1901 102),(R (R Z5040 u76 76) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2792,(R Z5821 u106 106),Z2792,Z2792⟩,⟨Z3595,(R Z6751 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,Z6943,(R u1 Z36 1)⟩,⟨Z974,Z4698,Z7609,Z974⟩,⟨Z2219,(R Z5240 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z6107,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4060 u76 76),(R Z7087 u88 88),(R u65 Z237 65)⟩,⟨Z1189,Z4800,Z1189,Z1189⟩,⟨Z2479,(R Z5402 u106 106),Z2479,Z2479⟩,⟨(R u63 Z3235 63),(R Z6352 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z429,Z4242,(R (R Z7210 u82 82) u88 88),Z429⟩,⟨(R u94 Z1536 94),(R Z4934 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2668 u36 36),Z5651,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,(R Z6647 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4488 u106 106),(R Z7401 u88 88),(R (R Z694 u30 30) u46 46)⟩,⟨Z1980,Z5058,Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z5858,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,(R Z6779 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z6994 u104 104),(R Z87 u82 82)⟩,⟨Z1027,(R Z4733 u76 76),Z7743,Z1027⟩,⟨Z2249,(R Z5295 u106 106),Z2249,Z2249⟩,⟨(R Z3093 u28 28),Z6152,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z285,(R Z4108 u76 76),(R Z7130 u104 104),Z285⟩,⟨(R Z1283 u90 90),(R (R Z4839 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2531 113),Z5440,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6423 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z472,(R (R Z4276 u36 36) u100 100),(R (R Z7258 u82 82) u104 104),Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u100 100),Z5705,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3496,Z6687,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4565 u36 36) u100 100),(R Z7469 u104 104),(R u15 Z731 15)⟩,⟨Z2040,Z5087,Z2040,Z2040⟩,⟨Z2883,(R Z5963 u82 82),Z2883,Z2883⟩,⟨Z3696,Z6813,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z3927,Z7030,Z141⟩,⟨Z1079,Z4753,Z7786,Z1079⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5323,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3126 63),(R Z6203 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4144,Z7162,(R u79 Z335 79)⟩,⟨(R Z1364 u28 28),Z4881,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2547 49),Z5484,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z6563,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z529 15),Z4320,(R Z7292 u82 82),(R u15 Z529 15)⟩,⟨Z1809,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1809,Z1809⟩,⟨Z2755,(R (R Z5775 u36 36) u100 100),Z2755,Z2755⟩,⟨Z3546,Z6728,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z763 15),Z4628,(R Z7528 u88 88),(R u15 Z763 15)⟩,⟨Z2121,(R (R (R Z5150 u36 36) u100 100) u106 106),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6019,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,Z6881,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z6915 u82 82),(R u65 Z23 65)⟩,⟨Z948,(R Z4670 u106 106),(R Z7556 u88 88),Z948⟩,⟨Z2189,(R Z5201 u106 106),Z2189,Z2189⟩,⟨(R u26 Z2983 26),Z6071,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z199 1),Z4030,Z7065,(R u1 Z199 1)⟩,⟨Z1168,Z4783,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3209 110),Z6272,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z380,Z4202,(R Z7193 u82 82),Z380⟩,⟨(R u94 Z1479 94),(R Z4918 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2622 113),(R (R Z5615 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3405,Z6612,Z3405,Z3405⟩⟩,⟨⟨(R u15 Z634 15),Z4456,Z7361,(R u15 Z634 15)⟩,⟨(R u102 Z1956 102),(R Z5045 u76 76),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),(R Z5839 u106 106),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3632,(R (R Z6757 u82 82) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z6949 u88 88),(R u1 Z40 1)⟩,⟨Z982,Z4710,(R Z7616 u104 104),Z982⟩,⟨Z2229,Z5254,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6116 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,(R Z4072 u76 76),(R Z7092 u88 88),Z249⟩,⟨Z1198,Z4809,Z1198,Z1198⟩,⟨(R u49 Z2514 49),Z5409,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R Z6368 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4248,(R Z7217 u82 82),(R u65 Z441 65)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z4939 u76 76),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R Z2672 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3456,(R Z6652 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z702,Z4496,(R Z7406 u88 88),Z702⟩,⟨Z2001,Z5067,Z2001,Z2001⟩,⟨Z2855,Z5869,Z2855,Z2855⟩,⟨Z3668,(R Z6793 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,Z7006,(R u1 Z102 1)⟩,⟨Z1045,(R Z4738 u76 76),(R Z7752 u104 104),Z1045⟩,⟨Z2258,Z5300,Z2258,Z2258⟩,⟨(R Z3097 u28 28),Z6164,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4116 u76 76),Z7135,(R u102 Z292 102)⟩,⟨(R u26 Z1296 26),Z4847,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2535 113),Z5450,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6444,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4288 u106 106),(R Z7269 u82 82),(R u26 Z478 26)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4962 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,Z6708,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4576 u36 36) u100 100),Z7482,(R u15 Z737 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5095 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z5975 u88 88),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,⟨Z3704,Z6843,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z158,Z3971,(R Z7038 u82 82),Z158⟩,⟨Z1086,Z4760,Z7807,Z1086⟩,⟨(R u110 Z2326 110),(R (R Z5342 u36 36) u100 100),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3140 63),(R Z6212 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4160,Z7170,(R u79 Z344 79)⟩,⟨(R u92 Z1371 92),(R Z4888 u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2551 49),(R Z5492 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z6571,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R Z4343 u106 106),(R Z7310 u88 88),(R u79 Z555 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R (R Z5779 u36 36) u100 100),Z2768,Z2768⟩,⟨Z3566,Z6732,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4636,(R (R Z7532 u88 88) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z5154 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),Z6025,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,Z6886,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z6899,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4650 u106 106),(R (R Z7539 u88 88) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2139,(R Z5177 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2958 113),(R Z6035 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3986,(R Z7048 u82 82),(R Z166 u36 36)⟩,⟨(R Z1097 u30 30),Z4766,(R Z7826 u104 104),(R Z1097 u30 30)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5351,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3164 127),(R Z6227 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z356,Z4170,(R Z7175 u82 82),Z356⟩,⟨(R u96 (R u92 Z1427 92) 96),Z4899,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u113 Z2573 113),Z5505,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3373,Z6584,Z3373,Z3373⟩⟩,⟨⟨Z580,Z4422,(R Z7315 u88 88),Z580⟩,⟨Z1887,(R Z5030 u76 76),Z1887,Z1887⟩,⟨(R Z2778 u38 38),(R (R Z5784 u36 36) u100 100),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,Z6743,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,Z6930,(R u65 Z28 65)⟩,⟨Z965,Z4680,(R Z7565 u88 88),Z965⟩,⟨Z2204,(R (R Z5212 u36 36) u100 100),Z2204,Z2204⟩,⟨(R Z3012 u106 106),Z6091,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4044,(R Z7075 u104 104),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4791,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5394,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3220 110),(R Z6296 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4216 u36 36) u100 100),(R Z7201 u82 82),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1493,(R Z4925 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z5637 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z6628,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z657 79),Z4466,Z7387,(R u79 Z657 79)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z5051 u76 76),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2815 63),(R Z5847 u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z6765 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z6956 u88 88),(R u1 Z45 1)⟩,⟨(R u92 Z1005 92),Z4720,Z7631,(R u92 Z1005 92)⟩,⟨Z2240,(R (R Z5273 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6135,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7100 u104 104),(R Z271 u38 38)⟩,⟨(R Z1207 u32 32),(R (R Z4828 u36 36) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u49 Z2524 49),Z5415,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z6384 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4262,(R Z7225 u82 82),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4946 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R Z5691 u106 106),Z2686,Z2686⟩,⟨Z3464,Z6667,Z3464,Z3464⟩⟩,⟨⟨(R u110 Z715 110),Z4508,Z7421,(R u110 Z715 110)⟩,⟨(R Z2024 u104 104),(R (R Z5078 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2875,Z5890,Z2875,Z2875⟩,⟨Z3686,(R Z6800 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,Z7015,(R u65 Z117 65)⟩,⟨Z1070,(R Z4746 u76 76),Z7761,Z1070⟩,⟨(R Z2267 u36 36),Z5310,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3111,(R (R Z6179 u82 82) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z309 15),Z4126,(R Z7152 u104 104),(R u15 Z309 15)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R Z4863 u36 36) u100 100),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u113 Z2540 113),(R (R Z5467 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6540,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4300,(R (R Z7277 u82 82) u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1782,(R Z4987 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2733 113),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,(R Z6717 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4582 u36 36) u100 100),(R Z7496 u88 88),(R u79 Z751 79)⟩,⟨Z2089,Z5101,Z2089,Z2089⟩,⟨Z2912,Z5995,Z2912,Z2912⟩,⟨Z3718,Z6862,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R (R Z6903 u82 82) u88 88),(R u1 Z9 1)⟩,⟨Z917,(R Z4660 u106 106),(R Z7545 u88 88),Z917⟩,⟨Z2146,Z5188,Z2146,Z2146⟩,⟨(R u26 Z2969 26),(R Z6047 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4010 u36 36) u100 100),Z7053,(R Z188 u76 76)⟩,⟨(R u94 Z1122 94),(R (R Z4774 u36 36) u100 100),Z7846,(R u94 Z1122 94)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5360,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3177,(R Z6240 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z366,Z4180,(R Z7183 u82 82),Z366⟩,⟨Z1447,Z4903,Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R (R Z5588 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z6596,Z3392,Z3392⟩⟩,⟨⟨(R Z590 u28 28),Z4438,Z7327,(R Z590 u28 28)⟩,⟨(R Z1896 u38 38),(R (R Z5037 u76 76) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z5788 u36 36) u100 100),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3591,(R Z6748 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z6937,(R u65 Z32 65)⟩,⟨Z970,Z4692,Z7595,Z970⟩,⟨Z2214,Z5220,Z2214,Z2214⟩,⟨(R (R Z3016 u90 90) u106 106),Z6100,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4054 u76 76),(R Z7082 u88 88),(R u65 Z226 65)⟩,⟨Z1185,Z4796,Z1185,Z1185⟩,⟨(R Z2476 u46 46),(R Z5399 u106 106),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3232 63),Z6319,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4232,(R (R Z7207 u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4931 u76 76),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2647,Z5648,Z2647,Z2647⟩,⟨Z3437,(R Z6636 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z671,Z4482,Z7395,Z671⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5055 u76 76),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),Z5853,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,Z6776,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z6968,(R u65 Z66 65)⟩,⟨Z1023,Z4728,Z7739,Z1023⟩,⟨Z2245,Z5289,Z2245,Z2245⟩,⟨Z3071,(R Z6143 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z277 102),(R Z4100 u76 76),Z7105,(R u102 Z277 102)⟩,⟨Z1274,Z4835,Z1274,Z1274⟩,⟨(R u113 Z2528 113),(R (R Z5433 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z6411,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4273 u36 36) u100 100),(R Z7254 u82 82),(R u26 Z465 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4951 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2695,Z5702,Z2695,Z2695⟩,⟨Z3489,Z6680,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4560 u36 36) u100 100),Z7451,(R u15 Z727 15)⟩,⟨Z2029,Z5084,Z2029,Z2029⟩,⟨Z2880,Z5956,Z2880,Z2880⟩,⟨Z3691,(R Z6805 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R Z7020 u104 104),(R u65 Z128 65)⟩,⟨Z1075,(R Z4750 u76 76),Z7775,Z1075⟩,⟨(R (R Z2291 u76 76) u106 106),Z5315,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3118 u128 128),(R Z6196 u82 82),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z328 79),Z4138,(R Z7157 u104 104),(R u79 Z328 79)⟩,⟨Z1356,(R (R Z4867 u36 36) u100 100),Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R (R Z5472 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z6552,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),Z4308,(R Z7286 u82 82),(R u15 Z518 15)⟩,⟨(R Z1788 u36 36),(R Z4998 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,Z6723,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z759 15),(R Z4622 u106 106),(R (R Z7524 u88 88) u104 104),(R u15 Z759 15)⟩,⟨Z2104,(R (R Z5128 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u49 Z2927 49),Z6007,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3729,Z6875,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z6910 u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z940,(R Z4666 u106 106),(R (R Z7551 u88 88) u104 104),Z940⟩,⟨Z2156,Z5193,Z2156,Z2156⟩,⟨(R u26 Z2978 26),Z6064,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4024 u106 106),Z7060,(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,Z4780,Z1153,Z1153⟩,⟨(R u110 (R Z2397 u106 106) 110),(R (R Z5376 u36 36) u100 100),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6264,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z377,Z4188,(R (R Z7188 u82 82) u88 88),Z377⟩,⟨(R Z1470 u30 30),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2610 49),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z6607,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),Z4448,Z7357,(R u15 Z621 15)⟩,⟨Z1911,(R (R Z5041 u76 76) u106 106),Z1911,Z1911⟩,⟨(R u102 Z2793 102),(R Z5822 u106 106),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3596,(R Z6754 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,Z6944,(R u1 Z37 1)⟩,⟨Z976,Z4700,Z7611,Z976⟩,⟨Z2223,Z5243,Z2223,Z2223⟩,⟨(R u63 Z3036 63),Z6108,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4062 u76 76),(R (R Z7088 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5404,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨(R u63 Z3237 63),(R Z6363 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R (R Z7212 u82 82) u88 88),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z4935 u76 76),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2669,(R (R Z5664 u36 36) u100 100),Z2669,Z2669⟩,⟨Z3452,(R Z6648 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4490,(R Z7402 u88 88),(R (R Z695 u30 30) u46 46)⟩,⟨Z1983,Z5061,Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z5859,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,Z6788,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z6999,Z88⟩,⟨Z1037,(R Z4734 u76 76),Z7747,Z1037⟩,⟨Z2252,(R Z5296 u106 106),Z2252,Z2252⟩,⟨(R Z3094 u28 28),Z6159,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4110 u76 76),Z7131,(R u102 Z286 102)⟩,⟨(R Z1285 u90 90),(R Z4842 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2532 113),Z5441,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z6424 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4282,(R Z7260 u82 82),(R u26 Z473 26)⟩,⟨Z1712,(R Z4958 u76 76),Z1712,Z1712⟩,⟨(R Z2699 u100 100),Z5706,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3498,Z6688,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4568 u36 36) u100 100),(R Z7471 u104 104),(R u15 Z732 15)⟩,⟨Z2050,Z5089,Z2050,Z2050⟩,⟨Z2884,(R Z5964 u82 82),Z2884,Z2884⟩,⟨Z3697,Z6815,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,Z3951,Z7034,Z146⟩,⟨Z1080,Z4755,Z7794,Z1080⟩,⟨(R Z2317 u46 46),Z5324,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3127 63),(R (R Z6207 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4150 u36 36) u100 100),Z7164,(R u79 Z340 79)⟩,⟨(R Z1366 u28 28),Z4882,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2548 49),Z5486,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,Z6564,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4330 u36 36) u100 100),(R Z7293 u88 88),(R u15 Z531 15)⟩,⟨(R Z1812 u100 100),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2757,(R (R Z5776 u36 36) u100 100),Z2757,Z2757⟩,⟨Z3547,Z6729,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z765 15),Z4630,(R Z7529 u88 88),(R u15 Z765 15)⟩,⟨Z2122,(R (R Z5151 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u113 Z2940 113),Z6020,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3741,Z6882,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R Z6916 u82 82),(R u65 Z24 65)⟩,⟨Z949,(R Z4672 u106 106),(R Z7558 u88 88),Z949⟩,⟨Z2191,Z5204,Z2191,Z2191⟩,⟨(R u26 Z2984 26),(R Z6075 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4032,Z7066,(R u1 Z200 1)⟩,⟨Z1171,Z4784,Z1171,Z1171⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5380 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3210 94),Z6276,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4204,(R (R Z7195 u82 82) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨(R u94 Z1480 94),(R Z4919 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2623 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3408,Z6619,Z3408,Z3408⟩⟩,⟨⟨Z643,Z4458,Z7374,Z643⟩,⟨(R u102 Z1957 102),(R Z5046 u76 76),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2799 102),(R Z5840 u106 106),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3633,(R Z6759 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R Z6950 u88 88),(R u1 Z41 1)⟩,⟨Z983,Z4712,(R Z7617 u104 104),Z983⟩,⟨Z2235,(R (R Z5269 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z6119,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,(R Z4074 u76 76),(R Z7093 u88 88),Z258⟩,⟨Z1201,Z4810,Z1201,Z1201⟩,⟨(R u49 Z2515 49),Z5410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),(R Z6371 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4250,(R Z7218 u82 82),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4940 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u36 36),(R (R Z5670 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3458,Z6655,Z3458,Z3458⟩⟩,⟨⟨(R u110 Z704 110),Z4498,(R Z7408 u88 88),(R u110 Z704 110)⟩,⟨Z2002,Z5069,Z2002,Z2002⟩,⟨Z2859,Z5870,Z2859,Z2859⟩,⟨Z3670,(R Z6796 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,Z7007,(R u1 Z103 1)⟩,⟨Z1046,(R Z4739 u76 76),(R Z7753 u104 104),Z1046⟩,⟨Z2261,Z5302,Z2261,Z2261⟩,⟨(R u92 Z3101 92),Z6167,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4118 u76 76),Z7136,(R u102 Z293 102)⟩,⟨(R u26 Z1297 26),Z4848,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2536 113),Z5451,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z6447,Z3317,Z3317⟩⟩,⟨⟨Z481,Z4290,(R Z7271 u82 82),Z481⟩,⟨(R Z1736 u36 36),(R Z4963 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z5764 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z6711,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4577 u36 36) u100 100),Z7486,(R u15 Z739 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5097,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z5976 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3708,Z6846,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,(R Z3974 u76 76),(R (R Z7039 u82 82) u88 88),Z162⟩,⟨Z1088,(R Z4761 u106 106),Z7811,Z1088⟩,⟨(R u110 Z2327 110),(R Z5345 u106 106),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3153 127),(R Z6215 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4162 u106 106),Z7171,(R u79 Z346 79)⟩,⟨(R u92 Z1375 92),Z4891,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2568 113),(R Z5493 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3363,Z6572,Z3363,Z3363⟩⟩,⟨⟨(R u79 Z556 79),(R Z4344 u106 106),(R Z7311 u88 88),(R u79 Z556 79)⟩,⟨Z1817,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1817,Z1817⟩,⟨Z2771,(R (R Z5780 u36 36) u100 100),Z2771,Z2771⟩,⟨Z3569,(R Z6734 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4638,(R Z7534 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),(R (R Z5155 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z6027,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R Z6887 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,Z6900,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4652 u106 106),(R Z7541 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,Z5179,Z2140,Z2140⟩,⟨Z2961,(R Z6036 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z167 u36 36),Z3988,(R Z7050 u82 82),(R Z167 u36 36)⟩,⟨(R u94 Z1110 94),Z4767,(R Z7832 u104 104),(R u94 Z1110 94)⟩,⟨(R u110 Z2377 110),(R (R Z5353 u36 36) u100 100),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3165 127),(R Z6228 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z359,Z4174,(R Z7178 u82 82),Z359⟩,⟨(R u92 Z1429 92),Z4900,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2575 113),Z5506,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z6591,Z3375,Z3375⟩⟩,⟨⟨(R Z586 u28 28),Z4424,(R Z7317 u88 88),(R Z586 u28 28)⟩,⟨(R Z1892 u38 38),(R Z5032 u76 76),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z5785 u36 36) u100 100),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3578,Z6745,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z6931,(R u65 Z29 65)⟩,⟨Z966,Z4682,(R Z7566 u88 88),Z966⟩,⟨Z2205,(R Z5215 u106 106),Z2205,Z2205⟩,⟨(R Z3013 u90 90),Z6092,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z218,Z4046,Z7077,Z218⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4792 u106 106),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5395,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3221 94),Z6300,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z406,Z4222,(R (R Z7202 u82 82) u88 88),Z406⟩,⟨(R Z1499 u95 95),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),Z5640,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R Z6631 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z658 79),Z4468,Z7389,(R u79 Z658 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5052 u76 76),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2826 63),(R Z5848 u106 106),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z6769,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z6957 u88 88),(R u65 Z62 65)⟩,⟨Z1006,Z4722,Z7632,Z1006⟩,⟨Z2241,(R (R Z5274 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6136,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4092 u76 76),Z7101,(R Z272 u38 38)⟩,⟨(R Z1208 u32 32),(R Z4831 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u113 Z2525 113),Z5416,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6393 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,Z4264,(R Z7226 u82 82),Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,(R Z5692 u106 106),Z2688,Z2688⟩,⟨Z3465,Z6668,Z3465,Z3465⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z4510,Z7422,(R u110 (R u94 Z716 94) 110)⟩,⟨(R Z2025 u104 104),Z5080,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2876,Z5930,Z2876,Z2876⟩,⟨Z3688,(R Z6801 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7016 u104 104),(R u65 Z118 65)⟩,⟨Z1071,(R Z4747 u76 76),Z7762,Z1071⟩,⟨Z2274,Z5311,Z2274,Z2274⟩,⟨(R u92 Z3112 92),(R (R Z6180 u82 82) u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4128,(R Z7153 u104 104),(R u15 Z315 15)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R Z4864 u36 36) u100 100),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2541,(R (R Z5469 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3324,(R Z6543 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4302,(R Z7282 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1783,(R Z4988 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,Z6718,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4584 u36 36) u100 100),(R Z7498 u88 88),(R u79 Z753 79)⟩,⟨Z2095,(R (R Z5117 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z5996,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R Z6864 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R Z6904 u82 82),(R u1 Z10 1)⟩,⟨Z922,(R Z4662 u106 106),(R (R Z7547 u88 88) u104 104),Z922⟩,⟨Z2150,Z5189,Z2150,Z2150⟩,⟨Z2971,(R Z6048 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4012 u36 36) u100 100),(R Z7054 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4777 u106 106),Z7847,(R (R Z1125 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5361,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R Z3198 u46 46),Z6244,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z369,Z4182,(R Z7185 u82 82),Z369⟩,⟨Z1467,(R Z4904 u76 76),Z1467,Z1467⟩,⟨(R u49 Z2598 49),(R Z5591 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,Z6599,Z3393,Z3393⟩⟩,⟨⟨(R Z591 u28 28),Z4440,Z7331,(R Z591 u28 28)⟩,⟨(R u102 Z1899 102),(R (R Z5038 u76 76) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,(R Z5818 u106 106),Z2790,Z2790⟩,⟨Z3593,(R Z6749 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z6939 u104 104),(R u65 Z34 65)⟩,⟨Z971,Z4694,Z7596,Z971⟩,⟨Z2217,Z5221,Z2217,Z2217⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6103 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4056 u76 76),(R Z7085 u88 88),(R u65 Z227 65)⟩,⟨Z1186,Z4797,Z1186,Z1186⟩,⟨(R Z2477 u46 46),(R Z5400 u106 106),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3233 63),Z6343,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4238,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z423 1)⟩,⟨(R u94 Z1534 94),(R Z4932 u76 76),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2652,Z5649,Z2652,Z2652⟩,⟨Z3439,(R Z6643 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z692 u30 30),Z4484,Z7396,(R Z692 u30 30)⟩,⟨Z1977,(R Z5056 u76 76),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z5855,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,Z6777,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z6969,(R u65 Z68 65)⟩,⟨Z1025,Z4730,Z7740,Z1025⟩,⟨Z2246,(R Z5293 u106 106),Z2246,Z2246⟩,⟨Z3085,(R Z6144 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z283 102),(R Z4104 u76 76),Z7106,(R u102 Z283 102)⟩,⟨Z1280,Z4836,Z1280,Z1280⟩,⟨(R u113 Z2529 113),(R Z5436 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6412,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4274 u36 36) u100 100),(R Z7255 u82 82),(R u26 Z469 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),Z5703,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3491,Z6683,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4562 u36 36) u100 100) u106 106),Z7458,(R u15 Z728 15)⟩,⟨Z2038,Z5085,Z2038,Z2038⟩,⟨Z2881,Z5959,Z2881,Z2881⟩,⟨Z3692,Z6808,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R Z7021 u104 104),(R u65 Z129 65)⟩,⟨Z1076,Z4751,(R Z7779 u104 104),Z1076⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z5317 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3124,(R Z6199 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4140,Z7158,(R u79 Z331 79)⟩,⟨Z1361,Z4879,Z1361,Z1361⟩,⟨(R u49 Z2545 49),(R Z5481 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,Z6559,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z519 15),Z4310,(R Z7290 u82 82),(R u15 Z519 15)⟩,⟨(R Z1789 u36 36),(R Z4999 u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z6724 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z760 15),(R Z4624 u106 106),(R Z7525 u88 88),(R u15 Z760 15)⟩,⟨Z2105,Z5135,Z2105,Z2105⟩,⟨(R u49 Z2929 49),Z6008,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3733,Z6876,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z6912 u82 82),(R u65 Z21 65)⟩,⟨Z941,(R Z4667 u106 106),(R Z7554 u88 88),Z941⟩,⟨(R Z2157 u46 46),(R (R Z5198 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u26 Z2980 26),Z6067,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4026,Z7062,(R (R Z193 u76 76) u100 100)⟩,⟨Z1154,Z4781,Z1154,Z1154⟩,⟨Z2401,(R (R Z5377 u36 36) u100 100),Z2401,Z2401⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6267 u104 104),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z378,Z4190,(R Z7189 u82 82),Z378⟩,⟨(R Z1471 u30 30),(R Z4913 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2619,(R (R Z5613 u36 36) u100 100),Z2619,Z2619⟩,⟨Z3399,Z6608,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),Z4452,Z7359,(R u15 Z622 15)⟩,⟨Z1923,(R Z5043 u76 76),Z1923,Z1923⟩,⟨(R u102 Z2795 102),Z5832,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3613,(R Z6755 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,Z6945,(R u1 Z38 1)⟩,⟨Z977,Z4706,(R Z7613 u104 104),Z977⟩,⟨Z2224,(R (R Z5248 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6112,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4064 u76 76),(R Z7089 u88 88),Z244⟩,⟨Z1194,(R (R Z4803 u36 36) u100 100),Z1194,Z1194⟩,⟨(R u49 Z2509 49),Z5405,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R Z6364 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4244,(R (R Z7213 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z4936 u76 76),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R Z2670 u36 36),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3454,(R Z6649 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4492,(R Z7403 u88 88),(R (R Z696 u30 30) u46 46)⟩,⟨Z1989,(R (R Z5063 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z5861,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,Z6790,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,Z7000,(R u1 Z91 1)⟩,⟨Z1038,(R Z4735 u76 76),(R Z7749 u104 104),Z1038⟩,⟨Z2254,(R Z5297 u106 106),Z2254,Z2254⟩,⟨(R Z3095 u28 28),Z6160,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4112 u76 76),Z7132,(R u102 Z288 102)⟩,⟨(R Z1286 u90 90),Z4845,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2533 113),Z5442,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6428,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4284,(R Z7264 u82 82),(R u26 Z475 26)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4959 u76 76) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2700,Z2700⟩,⟨Z3501,Z6703,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4572 u36 36) u100 100),(R Z7472 u104 104),(R u15 Z734 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5092 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2885,Z5968,Z2885,Z2885⟩,⟨Z3701,Z6817,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z147,Z3955,Z7036,Z147⟩,⟨Z1082,Z4756,(R Z7800 u104 104),Z1082⟩,⟨(R Z2318 u46 46),Z5325,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3128 63),(R (R Z6208 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4152 u36 36) u100 100),Z7165,(R u79 Z341 79)⟩,⟨(R u92 Z1369 92),(R Z4886 u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2549 49),(R Z5490 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z6567,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4332 u36 36) u100 100),Z7305,(R u79 Z550 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2762,(R (R Z5777 u36 36) u100 100),Z2762,Z2762⟩,⟨Z3563,Z6730,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z767 15),Z4632,(R Z7530 u88 88),(R u15 Z767 15)⟩,⟨Z2125,(R (R Z5152 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z6023,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R Z6884 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R Z6918 u88 88),(R u65 Z25 65)⟩,⟨Z950,Z4674,(R Z7559 u88 88),Z950⟩,⟨Z2192,Z5205,Z2192,Z2192⟩,⟨Z2986,Z6079,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z201 1),Z4034,Z7067,(R u1 Z201 1)⟩,⟨Z1174,Z4786,Z1174,Z1174⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5381 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3211 110),Z6288,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4206,(R Z7197 u82 82),(R (R Z401 u80 80) u104 104)⟩,⟨(R u94 Z1481 94),(R Z4921 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2624 113),(R Z5633 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3410,Z6623,Z3410,Z3410⟩⟩,⟨⟨(R u79 Z647 79),Z4460,(R Z7378 u104 104),(R u79 Z647 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5047 u76 76),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2801,(R Z5842 u106 106),Z2801,Z2801⟩,⟨Z3635,(R Z6761 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3856,(R Z6951 u88 88),(R u1 Z42 1)⟩,⟨Z986,Z4714,Z7622,Z986⟩,⟨Z2236,(R (R (R Z5270 u36 36) u100 100) u106 106),Z2236,Z2236⟩,⟨(R u127 Z3050 127),Z6120,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R Z4076 u76 76),(R Z7094 u88 88),Z261⟩,⟨(R Z1203 u32 32),Z4811,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u49 Z2516 49),Z5412,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3244 63),(R (R Z6375 u88 88) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R (R Z7220 u82 82) u104 104),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,(R (R Z5671 u36 36) u100 100),Z2678,Z2678⟩,⟨Z3460,Z6656,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z705 94),Z4500,(R Z7409 u88 88),(R u94 Z705 94)⟩,⟨Z2015,Z5070,Z2015,Z2015⟩,⟨Z2871,Z5871,Z2871,Z2871⟩,⟨Z3680,(R Z6797 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7008,(R u1 Z104 1)⟩,⟨Z1048,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7754,Z1048⟩,⟨(R Z2263 u36 36),Z5307,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3105,Z6168,Z3105,Z3105⟩⟩,⟨⟨Z294,(R Z4120 u76 76),Z7144,Z294⟩,⟨(R u26 Z1298 26),(R (R Z4860 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2537 113),Z5452,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6448,Z3318,Z3318⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4292,(R (R Z7273 u82 82) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1737 u38 38),(R Z4964 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z6712,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4578 u36 36) u100 100),Z7488,(R u15 Z741 15)⟩,⟨Z2083,Z5098,Z2083,Z2083⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z5980,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,⟨Z3713,Z6854,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3978,(R Z7043 u82 82),(R Z163 u36 36)⟩,⟨Z1089,Z4763,(R Z7822 u104 104),Z1089⟩,⟨(R u110 Z2329 110),Z5348,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3154 127),(R Z6216 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,(R Z4164 u106 106),Z7172,Z349⟩,⟨(R u92 Z1376 92),Z4895,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2569 113),Z5498,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3365,(R Z6575 u104 104),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R Z7312 u88 88),(R u79 Z557 79)⟩,⟨Z1871,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z5781 u36 36) u100 100),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3570,Z6735,Z3570,Z3570⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4640,(R Z7536 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z5156 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6028,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,Z6888,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3771,(R Z6901 u82 82),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R Z4654 u106 106),(R Z7543 u88 88),(R u26 Z875 26)⟩,⟨Z2144,Z5180,Z2144,Z2144⟩,⟨Z2965,Z6040,Z2965,Z2965⟩⟩,⟨⟨Z173,Z3998,(R Z7051 u82 82),Z173⟩,⟨(R u94 Z1111 94),Z4768,Z7835,(R u94 Z1111 94)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5356 u106 106),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3166 127),(R Z6231 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,Z4176,(R Z7180 u82 82),Z364⟩,⟨(R u96 (R u92 Z1438 92) 96),Z4901,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R Z2593 u82 82),Z5507,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,Z6592,Z3378,Z3378⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4430 u36 36) u100 100),(R Z7318 u88 88),(R Z588 u28 28)⟩,⟨(R Z1893 u38 38),(R Z5035 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R (R Z5786 u36 36) u100 100),Z2781,Z2781⟩,⟨Z3579,Z6746,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z6932 u88 88),(R u65 Z30 65)⟩,⟨Z967,Z4684,Z7592,Z967⟩,⟨Z2209,Z5218,Z2209,Z2209⟩,⟨(R (R Z3014 u90 90) u106 106),Z6095,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4050 u76 76),Z7080,(R u65 Z221 65)⟩,⟨(R Z1181 u95 95),Z4793,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2454,Z5396,Z2454,Z2454⟩,⟨(R u110 (R u94 Z3222 94) 110),Z6311,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R u1 Z411 1),Z4224,(R (R Z7205 u82 82) u88 88),(R u1 Z411 1)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z4929 u76 76),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2636 113),Z5644,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z6632 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4474 u36 36) u100 100),Z7390,(R u79 Z660 79)⟩,⟨(R u102 Z1969 102),(R Z5053 u76 76),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),(R Z5850 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R Z6772 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z6958 u88 88),(R u65 Z63 65)⟩,⟨(R u92 Z1016 92),Z4724,(R Z7734 u104 104),(R u92 Z1016 92)⟩,⟨Z2242,(R (R Z5275 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6139,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4096 u76 76) u106 106),Z7102,(R Z273 u38 38)⟩,⟨Z1235,Z4833,Z1235,Z1235⟩,⟨(R u113 Z2526 113),Z5417,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z6395 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,Z4266,(R (R Z7250 u82 82) u104 104),Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4949 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,Z5695,Z2691,Z2691⟩,⟨Z3467,Z6669,Z3467,Z3467⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z4512,(R Z7446 u104 104),(R u110 (R u94 Z717 94) 110)⟩,⟨(R Z2027 u104 104),(R Z5081 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2878,Z5934,Z2878,Z2878⟩,⟨Z3689,(R Z6803 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7017 u104 104),(R u65 Z126 65)⟩,⟨Z1072,(R Z4748 u76 76),Z7766,Z1072⟩,⟨(R (R Z2289 u100 100) u106 106),Z5312,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u92 Z3113 92),(R Z6184 u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R Z7155 u104 104),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z4865 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R (R Z5470 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z6544 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4304,(R Z7284 u82 82),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1786 u36 36),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z6721,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4586 u36 36) u100 100),(R Z7499 u88 88),(R u79 Z755 79)⟩,⟨Z2099,(R Z5120 u106 106),Z2099,Z2099⟩,⟨(R u49 Z2921 49),Z5999,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R Z6866 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R Z6907 u82 82),(R u1 Z18 1)⟩,⟨Z926,(R Z4664 u106 106),(R (R Z7549 u88 88) u104 104),Z926⟩,⟨Z2151,Z5190,Z2151,Z2151⟩,⟨(R u26 Z2972 26),Z6052,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z190 u100 100),Z4018,Z7055,(R Z190 u100 100)⟩,⟨Z1129,Z4778,Z7852,Z1129⟩,⟨(R u110 Z2390 110),(R (R Z5374 u36 36) u100 100),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3199 u30 30),Z6256,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z372,Z4184,(R Z7186 u82 82),Z372⟩,⟨(R Z1468 u30 30),(R Z4905 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2608 49),Z5595,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3394,Z6600,Z3394,Z3394⟩⟩,⟨⟨Z618,(R Z4442 u106 106),(R Z7355 u104 104),Z618⟩,⟨(R u102 Z1900 102),(R (R Z5039 u76 76) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2791 102),(R Z5820 u106 106),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3594,(R (R Z6750 u82 82) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z6941,Z35⟩,⟨Z973,Z4696,Z7604,Z973⟩,⟨Z2218,(R (R Z5237 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R Z6104 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4058 u76 76),(R Z7086 u88 88),(R u65 Z232 65)⟩,⟨Z1188,Z4798,Z1188,Z1188⟩,⟨(R Z2478 u46 46),(R Z5401 u106 106),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3234 63),Z6344,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4240,(R (R Z7209 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R u94 Z1535 94),(R Z4933 u76 76),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2665,Z5650,Z2665,Z2665⟩,⟨Z3445,(R Z6644 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z693 u46 46),(R Z4486 u106 106),(R Z7398 u88 88),(R Z693 u46 46)⟩,⟨Z1978,Z5057,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z5857,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z6778,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z6970,(R u65 Z70 65)⟩,⟨Z1026,Z4732,(R Z7741 u104 104),Z1026⟩,⟨Z2248,(R Z5294 u106 106),Z2248,Z2248⟩,⟨Z3088,Z6148,Z3088,Z3088⟩⟩,⟨⟨Z284,(R Z4106 u76 76),Z7128,Z284⟩,⟨(R Z1282 u90 90),Z4837,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2530 113),Z5439,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6416,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4275 u36 36) u100 100),(R Z7256 u82 82),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u100 100),Z5704,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3495,Z6684,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4564 u36 36) u100 100) u106 106),Z7465,(R u15 Z730 15)⟩,⟨Z2039,Z5086,Z2039,Z2039⟩,⟨Z2882,Z5960,Z2882,Z2882⟩,⟨Z3694,(R Z6811 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,Z7029,(R u65 Z130 65)⟩,⟨Z1077,Z4752,(R Z7781 u104 104),Z1077⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5320 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3125 63),(R Z6200 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4142,Z7161,(R u79 Z334 79)⟩,⟨(R Z1362 u28 28),Z4880,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2546 49),Z5482,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z6560,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z524 15),Z4312,(R Z7291 u82 82),(R u15 Z524 15)⟩,⟨Z1808,(R Z5000 u76 76),Z1808,Z1808⟩,⟨Z2753,(R (R Z5774 u36 36) u100 100),Z2753,Z2753⟩,⟨Z3545,Z6726,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z762 15),Z4626,(R Z7526 u88 88),(R u15 Z762 15)⟩,⟨Z2107,(R (R Z5149 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u49 Z2930 49),Z6012,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3735,Z6877,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z6914 u82 82),(R u65 Z22 65)⟩,⟨Z943,(R Z4668 u106 106),(R Z7555 u88 88),Z943⟩,⟨(R Z2159 u46 46),Z5200,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u26 Z2981 26),Z6068,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z194,Z4028,Z7063,Z194⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z6268 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z379,Z4192,(R Z7192 u82 82),Z379⟩,⟨(R u94 Z1478 94),(R Z4917 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2621 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3401,Z6611,Z3401,Z3401⟩⟩,⟨⟨(R u15 Z630 15),Z4454,Z7360,(R u15 Z630 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5044 u76 76),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2796 102),Z5834,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,(R Z6756 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R Z6946 u88 88),(R u1 Z39 1)⟩,⟨Z980,Z4708,(R Z7615 u104 104),Z980⟩,⟨Z2225,(R Z5251 u106 106),Z2225,Z2225⟩,⟨Z3042,(R Z6115 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z247,(R Z4070 u76 76),(R Z7090 u88 88),Z247⟩,⟨Z1195,(R Z4806 u106 106),Z1195,Z1195⟩,⟨(R u49 Z2510 49),Z5406,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R Z6367 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R (R Z7214 u82 82) u88 88),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z4937 u76 76),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R Z2671 u36 36),(R (R Z5668 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3455,(R Z6651 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4494,(R (R Z7404 u88 88) u104 104),(R (R Z697 u30 30) u46 46)⟩,⟨Z1990,(R Z5066 u106 106),Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z5864,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,Z6791,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R Z7002 u104 104),(R u1 Z92 1)⟩,⟨Z1044,(R Z4736 u76 76),(R Z7751 u104 104),Z1044⟩,⟨Z2255,Z5299,Z2255,Z2255⟩,⟨(R Z3096 u28 28),Z6163,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4114 u76 76),Z7134,(R u102 Z289 102)⟩,⟨Z1287,Z4846,Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z5447 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6432,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4286 u106 106),(R Z7267 u82 82),(R u26 Z476 26)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4961 u76 76),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z6707,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4574 u36 36) u100 100),Z7481,(R u15 Z735 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5094,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2886,(R Z5973 u88 88),Z2886,Z2886⟩,⟨Z3703,(R Z6841 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,Z3959,(R Z7037 u82 82),Z152⟩,⟨Z1083,(R (R Z4758 u36 36) u100 100),(R Z7802 u104 104),Z1083⟩,⟨(R Z2319 u46 46),Z5326,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3136 63),(R Z6211 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4158,Z7166,(R u79 Z343 79)⟩,⟨(R u92 Z1370 92),(R Z4887 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2550 49),(R Z5491 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z6568,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R Z4341 u106 106),(R Z7307 u88 88),(R u79 Z551 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,(R (R Z5778 u36 36) u100 100),Z2764,Z2764⟩,⟨Z3564,(R Z6731 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z811,Z4634,(R Z7531 u88 88),Z811⟩,⟨(R Z2130 u106 106),(R (R Z5153 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z6024,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,Z6885,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z6925 u104 104),(R u65 Z26 65)⟩,⟨Z960,Z4676,(R Z7560 u88 88),Z960⟩,⟨Z2197,Z5206,Z2197,Z2197⟩,⟨Z2992,Z6080,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z211 1),Z4038,(R Z7068 u88 88),(R u1 Z211 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4787,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5390 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3212 94),Z6291,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4208,(R Z7199 u82 82),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u94 Z1482 94),(R Z4922 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2632 113),(R Z5635 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6625,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),Z4462,(R Z7380 u104 104),(R u79 Z648 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5048 u76 76),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2806,(R Z5845 u106 106),Z2806,Z2806⟩,⟨Z3637,(R Z6762 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R (R Z6952 u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z989,Z4716,Z7626,Z989⟩,⟨Z2237,(R (R Z5271 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6131,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7097,(R Z269 u38 38)⟩,⟨(R Z1204 u32 32),Z4812,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u49 Z2518 49),Z5413,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),(R (R Z6376 u88 88) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R Z7222 u82 82),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4944 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2680,Z5685,Z2680,Z2680⟩,⟨Z3462,Z6663,Z3462,Z3462⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4502,(R Z7410 u88 88),(R u110 (R u94 Z707 94) 110)⟩,⟨Z2016,Z5073,Z2016,Z2016⟩,⟨Z2872,Z5872,Z2872,Z2872⟩,⟨Z3682,(R Z6798 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R Z7009 u104 104),(R u65 Z115 65)⟩,⟨Z1063,(R Z4743 u76 76),Z7757,Z1063⟩,⟨(R Z2264 u36 36),Z5308,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u92 Z3106 92),(R Z6172 u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z300,Z4122,Z7149,Z300⟩,⟨(R u26 Z1308 26),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2538 113),Z5453,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z6536,Z3319,Z3319⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4294,(R (R Z7275 u82 82) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z4965 u76 76),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2731 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,Z6713,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4579 u36 36) u100 100),(R Z7491 u88 88),(R u79 Z747 79)⟩,⟨Z2084,Z5099,Z2084,Z2084⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z5991,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,⟨Z3715,Z6855,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3980,(R Z7044 u82 82),(R Z164 u36 36)⟩,⟨Z1092,Z4764,(R Z7824 u104 104),Z1092⟩,⟨Z2338,Z5349,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6223 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z4166,(R Z7173 u82 82),Z353⟩,⟨(R Z1393 u95 95),Z4896,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2570 113),Z5503,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3368,Z6579,Z3368,Z3368⟩⟩,⟨⟨(R Z562 u76 76),Z4352,(R (R Z7313 u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1885,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1885,Z1885⟩,⟨(R Z2776 u38 38),(R (R Z5782 u36 36) u100 100),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3572,Z6738,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4646,(R Z7537 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z5175 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6031,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,Z6896,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35553 ok35553)
