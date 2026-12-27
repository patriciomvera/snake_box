import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s30573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 1008919577168183374) (lf 15100813457) (lf 15100813457)) (node (lf 43435608825863) (lf 1135024762163953750) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925283) (lf 7748542329347709157414) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652559494) (lf 3457359) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 102816082649227) (lf 8265069165716397735952) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315431437) (lf 1044940129527726140) (lf 7315431437) (lf 7315431437)) (node (lf 1925227) (lf 8707800052675719594040) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 878294295977984016) (lf 14161240211) (lf 14161240211)) (node (lf 11289920813158002606098) (lf 9298113862040845713436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211795902611) (lf 8707709956493916209164) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072825) (lf 129755660517446) (lf 2072825) (lf 2072825))) (node (node (lf 51131384569877) (lf 1116999921246863400) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 1135017065582231596) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 17249050861))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 11342749829) (lf 117658683834454) (lf 11342749829) (lf 11342749829)) (node (lf 1646665) (lf 860280997248581652) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 7674692304856976687146) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 819738698689380376) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 13960208464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194667) (lf 8707755018878469062716) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295441557) (lf 756694357796782104) (lf 14295441557) (lf 14295441557)) (node (lf 1466517) (lf 1116985074618040360) (lf 1466517) (lf 1466517)) (node (lf 1531274456545771588) (lf 8117477196528920117260) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712130743) (lf 8707854109065387671632) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386137229) (lf 7516553251) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 1117012562409111596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890928797) (lf 7674674287159932289060) (lf 123709890928797) (lf 123709890928797)) (lf 2105595))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 945860936114782244) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 120957688315946) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3342691) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 7600959361861928157208) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 6125057699778824273932) (lf 6510223433) (lf 6510223433)) (node (lf 16040943823) (lf 8117459212916736180292) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642887) (lf 107212853051420) (lf 14429642887) (lf 14429642887)) (node (lf 11437512780695877238806) (lf 1008898683024703528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 8117306064141126238228) (lf 118211661586583) (lf 118211661586583)) (lf 16712130745)) (node (node (lf 10551960966120767406094) (lf 1135014320159031342) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 139100906021021) (lf 1116988373153480750) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 8707745998485074772004) (lf 1827023) (lf 1827023)) (lf 8658067553))) (node (node (node (lf 11342585991) (lf 3293509) (lf 11342585991) (lf 11342585991)) (node (lf 7046897705) (lf 954842291477250064) (lf 7046897705) (lf 7046897705)) (node (lf 6241787979) (lf 12819251250) (lf 6241787979) (lf 6241787979)) (node (lf 108807751488355205487820840) (lf 7674728341350577111096) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 7583686673) (lf 1008892084880769052) (lf 7583686673) (lf 7583686673)) (node (lf 114912791167120) (lf 93467883945996) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056435) (lf 8707809066472044118084) (lf 2056435) (lf 2056435))) (node (node (lf 1946378251) (lf 92363473387560) (lf 1946378251) (lf 1946378251)) (node (lf 3825541145) (lf 1008906378532012076) (lf 3825541145) (lf 3825541145)) (node (lf 121510733373595) (lf 8707745989688981749780) (lf 121510733373595) (lf 121510733373595)) (lf 16846315739)) (node (node (lf 1318945) (lf 102265521045562) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 954873079682203720) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 8707908128071660404772) (lf 942181) (lf 942181)) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1135020368882270286) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 1135030259722092640) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 115459861659686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033271307) (lf 3277139) (lf 5033271307) (lf 5033271307)) (node (lf 837765199679471754) (lf 981863891120898064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1044942878508122180) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 129754720993336) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074131) (lf 878297594512916496) (lf 46730922074131) (lf 46730922074131)) (node (lf 16308953267) (lf 1116978477548830748) (lf 16308953267) (lf 16308953267)) (node (lf 120410953375891) (lf 7748515293456293724172) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980418773) (lf 8560226109981379395658) (lf 16980418773) (lf 16980418773))) (node (node (lf 85837127663781805736280076) (lf 107214597963820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584825526706189451290) (lf 113257214492716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321693) (lf 6936741473815424745508) (lf 6510321693) (lf 6510321693)) (lf 141304224653501))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 1008926176385433690) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 990896931314827284) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876133) (lf 107763548586026) (lf 1876133) (lf 1876133))) (node (node (lf 3020038157) (lf 3318163) (lf 3020038157) (lf 3020038157)) (node (lf 7315234853) (lf 954846689523761176) (lf 7315234853) (lf 7315234853)) (node (lf 8781650092016033906830) (lf 14966997074) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 114361826410556) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 107212584615960) (lf 1237015) (lf 1237015)) (node (lf 1515685) (lf 783718701655769128) (lf 1515685) (lf 1515685)) (node (lf 14832804051) (lf 8117504218126684389388) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 129756465823826) (lf 16577781943) (lf 16577781943))) (node (node (lf 6936696433977169445004) (lf 136350381572140) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 1135030259721961516) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197329564) (lf 7231970443788607258660) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2056439))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 684626315713904656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 990896932388569124) (lf 7181393995) (lf 7181393995)) (node (lf 15503777959) (lf 101167015591986) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3244397) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 954846691403137048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 7231862344203410636812) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 7748542345840383574084) (lf 16040714415) (lf 16040714415))) (node (node (lf 1261025489527685140) (lf 900827138327379996) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 100617327796375) (lf 837765192095219756) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 6936804515414115024916) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712016057)) (node (node (lf 1564833) (lf 954863187500105782) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 900819988549009462) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 111061680865316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056889))) (node (node (node (lf 11342585989) (lf 3375433) (lf 11342585989) (lf 11342585989)) (node (lf 12416524453) (lf 79172353753104) (lf 12416524453) (lf 12416524453)) (node (lf 7315480645) (lf 891817741928415288) (lf 7315480645) (lf 7315480645)) (node (lf 136904835915977) (lf 8707746009480191049784) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 936836693155233932) (lf 3375485) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 368657) (lf 783712104586002460) (lf 368657) (lf 368657)) (node (lf 1728595) (lf 6936804511016068513804) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8560280149878373056580) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 10537361555) (lf 10537361555)) (node (lf 11511308765289750265880) (lf 900822184887795756) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 8707773011286746021908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 6509830173) (lf 963880284506996808) (lf 6509830173) (lf 6509830173)) (node (lf 5704851525) (lf 1135017065582559304) (lf 5704851525) (lf 5704851525)) (node (lf 106994141370981130044981282) (lf 8560118003799113007142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 116555749425187) (lf 1400995) (lf 1400995)) (node (lf 127007486189767) (lf 860288693293219852) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258149) (lf 8707908129171172032550) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 702645107706527768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 14966898758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 7453367414664683094076) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 954852740864573456) (lf 86321931657363) (lf 86321931657363)) (node (lf 133603213631667) (lf 837761893560320040) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 8707745985290935238668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461781422292) (lf 120959835799626) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 103914386186389) (lf 113262784528428) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393267) (lf 116555749425196) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 93469494558756) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 860285396368900132) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 108863060230186) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 83570400264216) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 14765514844) (lf 7583965263) (lf 7583965263)) (node (lf 15906717924) (lf 120958896275516) (lf 15906717924) (lf 15906717924))) (node (node (lf 5838921751) (lf 963859940656201752) (lf 5838921751) (lf 5838921751)) (node (lf 1351829) (lf 900812291967615016) (lf 1351829) (lf 1351829)) (node (lf 121510330671253) (lf 8117513225325939146764) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295481) (lf 8707908158857985982556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8117414155484147122316) (lf 900827139535339566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 7822239238048180518958) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 103365099356196) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2023647))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 702640714223419408) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 12819152934) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500755017) (lf 115460666966066) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892706443) (lf 3457393) (lf 13892706443) (lf 13892706443)) (node (lf 385069) (lf 1134990677303492632) (lf 385069) (lf 385069)) (node (lf 62127843385361) (lf 90169349013516) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 8707773037675025088580) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 963865983540641836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 8707691946493453205524) (lf 67626206978123) (lf 67626206978123)) (lf 8389615723)) (node (node (lf 1564827) (lf 1008913531129298998) (lf 1564827) (lf 1564827)) (node (lf 1056825) (lf 1008906379606097974) (lf 1056825) (lf 1056825)) (node (lf 123709890896033) (lf 8117504231320823922724) (lf 123709890896033) (lf 123709890896033)) (lf 17249050873))) (node (node (node (lf 11342651537) (lf 3162443) (lf 11342651537) (lf 11342651537)) (node (lf 1400875) (lf 8264925050528321617936) (lf 1400875) (lf 1400875)) (node (lf 7315480589) (lf 12819300408) (lf 7315480589) (lf 7315480589)) (node (lf 128108474212521) (lf 8707755016679445807160) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5570453523) (lf 3539325) (lf 5570453523) (lf 5570453523)) (node (lf 925737) (lf 837755300114546716) (lf 925737) (lf 925737)) (node (lf 63228026200147) (lf 101164465455116) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980582643) (lf 7748542346939895201862) (lf 16980582643) (lf 16980582643))) (node (node (lf 12550627475) (lf 927848736896958504) (lf 12550627475) (lf 12550627475)) (node (lf 101717107875993) (lf 1116994970222805036) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555817045) (lf 127553281785876) (lf 53332555817045) (lf 53332555817045)) (lf 14020102025499227422780)) (node (node (lf 270353) (lf 109962102440008) (lf 270353) (lf 270353)) (node (lf 1026937276696404162) (lf 1117005965339525198) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876163) (lf 7305793449980110340134) (lf 1876163) (lf 1876163)) (lf 3457297)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 10773348923201055662114) (lf 1135023667417153620) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7896134315035445444742) (lf 990896930777956364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906709733) (lf 101166478721066) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 7315234859) (lf 6715371531134182948888) (lf 7315234859) (lf 7315234859)) (node (lf 114912858300559) (lf 14966931530) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 8707746011679214305340) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657349) (lf 1008913528579162128) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515699) (lf 963862685005742120) (lf 1515699) (lf 1515699)) (node (lf 51132995625029) (lf 8707754992490189996044) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 115462680232016) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 119857706909740) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 1008923970718318636) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890977949) (lf 8707664933691781955620) (lf 123709890977949) (lf 123709890977949)) (lf 1007735))) (node (node (node (lf 1155205) (lf 3227955) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 1135030264486920288) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1004410480049553444) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 111062083518506) (lf 16040927463) (lf 16040927463))) (node (node (lf 85771571798154) (lf 3162467) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 44535523123217) (lf 15839256684) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 8707908141265799938108) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 89620399128600) (lf 14429659287) (lf 14429659287)) (node (lf 11437233557518980268054) (lf 954855487496159272) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1761367) (lf 8560280119092047478796) (lf 1761367) (lf 1761367)) (lf 1693419988264484920)) (node (node (lf 270351) (lf 981891932828155950) (lf 270351) (lf 270351)) (node (lf 68723570745373) (lf 927837188266770478) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 7674728330355460833316) (lf 778319) (lf 778319)) (lf 9445859000902036996286))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 783705503087034384) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 12819185706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 8560136028093227171896) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3154452497) (lf 783712100156801052) (lf 3154452497) (lf 3154452497)) (node (lf 123709085573265) (lf 91268860657676) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 8560226106682844512324) (lf 1990771) (lf 1990771))) (node (node (lf 12416458905) (lf 1008913529384468508) (lf 12416458905) (lf 12416458905)) (node (lf 3825655849) (lf 1135002771930857516) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 7453367392674450538516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599027)) (node (node (lf 1826967) (lf 900827140340645946) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 8265069196502723313736) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 120957285662756) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162371))) (node (node (node (lf 756688309946728580) (lf 3391821) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90067113590792198824411146) (lf 9150404794865009737744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241787917) (lf 882810542942093372) (lf 6241787917) (lf 6241787917)) (node (lf 1049465172316979368) (lf 8560199078488010473528) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 7231970430594467725324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072819) (lf 8707800060372300988486) (lf 2072819) (lf 2072819))) (node (node (lf 14698373275) (lf 1008913530189774888) (lf 14698373275) (lf 14698373275)) (node (lf 16711622825) (lf 981894675969933356) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 6936723459416915230756) (lf 6241869909) (lf 6241869909)) (lf 16980599005)) (node (node (lf 10805813393) (lf 954876383787122766) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 1117009263874408532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 8560172046994641551398) (lf 1892547) (lf 1892547)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 1008919579315667022) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 56630687899719) (lf 9298167939321234718810) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 114360350015526) (lf 1990851) (lf 1990851))) (node (node (lf 900812294652559492) (lf 3490127) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 129205167055019) (lf 927820695592353808) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628045) (lf 13154902084) (lf 7315628045) (lf 7315628045)) (node (lf 8255283307) (lf 115461069619256) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161436819) (lf 79167790276624) (lf 14161436819) (lf 14161436819)) (node (lf 11289920815357025861650) (lf 8265123215508996046876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605361361107) (lf 7305793435686459179020) (lf 133605361361107) (lf 133605361361107)) (node (lf 16711983317) (lf 8707908146763358076998) (lf 16711983317) (lf 16711983317))) (node (node (lf 51131384569869) (lf 1135014319756378152) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 954876376337989676) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 8560036937906308562980) (lf 68725987057749) (lf 68725987057749)) (lf 17249050845))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 15369314469) (lf 117655261069379) (lf 15369314469) (lf 15369314469)) (node (lf 44535120453701) (lf 909832138022010900) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 103365502009386) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263563) (lf 3391835) (lf 1946263563) (lf 1946263563)) (node (lf 59926403964941) (lf 837753097467297816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 14966980688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 7674755365147364638780) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537312389) (lf 878294296514854936) (lf 10537312389) (lf 10537312389)) (node (lf 12685090981) (lf 1134999473395957800) (lf 12685090981) (lf 12685090981)) (node (lf 1531274456545771540) (lf 8560199054298754662412) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577880279) (lf 8707908152260916215888) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572181645) (lf 10939662380) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 1135026961187029036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218653) (lf 101166076067876) (lf 139103322218653) (lf 139103322218653)) (lf 2105591))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 684626311150501904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1004418176631062564) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 127554758180906) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 3178857) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 900803495874592792) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 6272631652368769122316) (lf 7583965257) (lf 7583965257)) (node (lf 16040943791) (lf 8560181070686570725444) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 1116985074618597416) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 91269397528596) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456441)) (node (node (lf 1319067) (lf 900827140072210486) (lf 1319067) (lf 1319067)) (node (lf 16980091037) (lf 1135002771931398190) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (lf 1056893))) (node (node (node (lf 13490069639) (lf 3342661) (lf 13490069639) (lf 13490069639)) (node (lf 11342766245) (lf 963849490866208784) (lf 11342766245) (lf 11342766245)) (node (lf 7315529803) (lf 1044940128856637490) (lf 7315529803) (lf 7315529803)) (node (lf 108807456308923179341512744) (lf 107764488110136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 368681) (lf 85769423519772) (lf 368681) (lf 368681)) (node (lf 123159329751184) (lf 8560054939110678544396) (lf 123159329751184) (lf 123159329751184)) (node (lf 1990867) (lf 120959433146436) (lf 1990867) (lf 1990867))) (node (node (lf 3959660571) (lf 107213658357800) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 100063074762796) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 108861583835156) (lf 138003407855819) (lf 138003407855819)) (lf 16846315707)) (node (node (lf 2214830105) (lf 107214866874426) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 963880278936961096) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 7674611237864660615206) (lf 876647) (lf 876647)) (lf 3326211)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1135043453861691504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 120957419880486) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3293523) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 1008885488885170192) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 1062957277017636932) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 8707854095871248138296) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 133605092909203) (lf 107761535320076) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072805) (lf 8707800062571324244042) (lf 2072805) (lf 2072805))) (node (node (lf 85837127663780156267462668) (lf 109962102112300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11585104750433446281242) (lf 1117005965339246636) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057693) (lf 7231889378995314442276) (lf 68725987057693) (lf 68725987057693)) (lf 16980484317))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 119857707090010) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477224663142154308) (lf 1044940126843371540) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15369543845) (lf 8560172049193664806954) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020136461) (lf 3375457) (lf 3020136461) (lf 3020136461)) (node (lf 4094009357) (lf 963853888912719896) (lf 4094009357) (lf 4094009357)) (node (lf 1712209) (lf 1004423677276291154) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 8560226102284798001212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 1677910023) (lf 1677910023)) (node (lf 1515669) (lf 819747498674798632) (lf 1515669) (lf 1515669)) (node (lf 14295916741) (lf 8560226075896518934540) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 127558113624156) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117288054694580748428) (lf 136352529055788) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107771) (lf 136347495825452) (lf 8389107771) (lf 8389107771)) (node (lf 9298167940976811344028) (lf 7305757420083579682852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2056431))) (node (node (node (lf 4765048839) (lf 3277117) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9150269686876188377104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 1004423674189283364) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 103366038880306) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 963853890657894424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 7305649320498383061004) (lf 7583965201) (lf 7583965201)) (node (lf 1076488969238724782) (lf 111063828348996) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10330428900450345598996) (lf 927831143905607708) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 900815587817930796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 7748461254658811691028) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956185273)) (node (node (lf 1826977) (lf 954870335600754742) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 9150485880549023481910) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 8117477209723059650596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8657969249))) (node (node (node (lf 13490069637) (lf 3424585) (lf 13490069637) (lf 13490069637)) (node (lf 15637749925) (lf 1116971880478507024) (lf 15637749925) (lf 15637749925)) (node (lf 5033730061) (lf 909832140437930040) (lf 5033730061) (lf 5033730061)) (node (lf 136904835915945) (lf 7674737348549831868472) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 925741) (lf 819740901605031964) (lf 925741) (lf 925741)) (node (lf 50033618231379) (lf 7231952416195958210572) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 8707854102468317904964) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 878304193193394216) (lf 10537361547) (lf 10537361547)) (node (lf 12416639145) (lf 954865381221548076) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 114359142055956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9298289549712696230074)) (node (node (lf 2214797329) (lf 981894683016511560) (lf 2214797329) (lf 2214797329)) (node (lf 55531042054213) (lf 954876378217087054) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 8707691956389057855526) (lf 1892581) (lf 1892581)) (lf 3244301)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 116555749425219) (lf 1466531) (lf 1466531)) (node (lf 113812943986823) (lf 909832137485139980) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693637) (lf 6936804527508742930474) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 702645112269930520) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 1044943978019749958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 7674728343549600366652) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 963877532305375248) (lf 10268876947) (lf 10268876947)) (node (lf 133603213598867) (lf 900812289283031080) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 7674737324360576057356) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 127556905664586) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 116559171977260) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399583387) (lf 1117009263874179116) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 8560054952304818077732) (lf 8389369885) (lf 8389369885)) (lf 9445872513899808129212))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 123156241973344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 860288694903832612) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 8707755008982864412714) (lf 7047274567) (lf 7047274567))) (node (node (lf 702640716170477700) (lf 3490145) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723173) (lf 1116976278525018136) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 14967079004) (lf 5436465169) (lf 5436465169)) (node (lf 16913375466) (lf 127555966140476) (lf 16913375466) (lf 16913375466))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 10268893331) (lf 10268893331)) (node (lf 846777896962130068) (lf 8265069178910537269288) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14832803989) (lf 120955675049996) (lf 14832803989) (lf 14832803989)) (lf 70926621024313)) (node (node (lf 8117414157133615890572) (lf 927848737299611694) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 819750797209681966) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 8560136017098110894116) (lf 794719) (lf 794719)) (lf 2023615))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 756683905188560912) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461643) (lf 14966636582) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642341) (lf 120958225186866) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 3154485265) (lf 756690502258327580) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192721) (lf 8560027917512914272268) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 7748569367438147846212) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416393367) (lf 963859940924637212) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 1008901980485435436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 103364025614356) (lf 51133398212635) (lf 51133398212635)) (lf 8389615707)) (node (node (lf 1826971) (lf 100066497790006) (lf 1826971) (lf 1826971)) (node (lf 1441222253529727008) (lf 1116992771199991862) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1153045214564942032) (lf 8560226089090658467876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249050849))) (node (node (node (lf 13490135185) (lf 3260747) (lf 13490135185) (lf 13490135185)) (node (lf 32438747504683) (lf 783705507516235792) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241787973) (lf 14966784056) (lf 6241787973) (lf 6241787973)) (node (lf 136904835670185) (lf 7674755362948341383224) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 7583637521) (lf 9297996768450533867548) (lf 7583637521) (lf 7583637521)) (node (lf 50033483997203) (lf 8117396131735627300876) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712098005) (lf 111063962566726) (lf 16712098005) (lf 16712098005))) (node (node (lf 14698111123) (lf 954870334661230632) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 1135009369000722476) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321755) (lf 129752305074196) (lf 6510321755) (lf 6510321755)) (lf 114852675792889672121417788)) (node (node (lf 6509830161) (lf 109964249923656) (lf 6509830161) (lf 6509830161)) (node (lf 954873085387358340) (lf 1135020364117442638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876131) (lf 7453367402570055188518) (lf 1876131) (lf 1876131)) (lf 3490065)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 981902379597906006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1044940126306500620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908965) (lf 8560118005998136262698) (lf 1908965) (lf 1908965))) (node (node (lf 13624369291) (lf 3473751) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 756688307798474776) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967751) (lf 990902981514461258) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 7674737350748855124028) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537345173) (lf 89619862257680) (lf 10537345173) (lf 10537345173)) (node (lf 12685041829) (lf 981877083783659560) (lf 12685041829) (lf 12685041829)) (node (lf 51132995624981) (lf 7674755338759085572108) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 120960238452816) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506840682645) (lf 119859854393388) (lf 121506840682645) (lf 121506840682645)) (node (lf 7010609527555859234970) (lf 117655261069356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 6936804524210208047140) (lf 121510733455517) (lf 121510733455517)) (lf 1007727))) (node (node (node (lf 1220741) (lf 3277107) (lf 1220741) (lf 1220741)) (node (lf 100616656707719) (lf 136350381572208) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 891817740586237988) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 114360618450986) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771370446980) (lf 3195235) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154468903) (lf 819738702581776408) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 15839518828) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 7674737355146901635140) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 107212585173016) (lf 12282159251) (lf 12282159251)) (node (lf 11437512781245968695334) (lf 9298113868637915480104) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12617996332616565440534) (lf 8707854071681992327180) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 13872528070710259417144)) (node (node (lf 221207) (lf 1008913530592428078) (lf 221207) (lf 221207)) (node (lf 11658900734477227884572) (lf 954858786031042606) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1843423) (lf 107763145932836) (lf 1843423) (lf 1843423)) (lf 2105473))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 3825541157) (lf 819734300642869264) (lf 3825541157) (lf 3825541157)) (node (lf 1053955576127045770) (lf 882810542271004722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129453998121) (lf 8707709980683172020280) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 7583686697) (lf 819740897712635932) (lf 7583686697) (lf 7583686697)) (node (lf 123709085524113) (lf 8560036924712169029644) (lf 123709085524113) (lf 123709085524113)) (node (lf 8255332403) (lf 8707800059272789360708) (lf 8255332403) (lf 8255332403))) (node (node (lf 828750302635278484) (lf 107212853608476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825655833) (lf 900819985864507436) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 7674728321559367811092) (lf 121510733439179) (lf 121510733439179)) (lf 16980599019)) (node (node (lf 1564815) (lf 927843788759089210) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 927851481917931592) (lf 614467) (lf 614467)) (node (lf 1153045214564843680) (lf 127554355527716) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3187075))) (node (node (node (lf 900803498022584452) (lf 3359055) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 90068884532267570048622626) (lf 837748703044780048) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315529741) (lf 891817742196850748) (lf 7315529741) (lf 7315529741)) (node (lf 9150634525732254580904) (lf 8707773031077955321912) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 32439284424723) (lf 927827292662120476) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222074355730) (lf 7453331359479384997900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990869) (lf 115462009143366) (lf 1990869) (lf 1990869))) (node (node (lf 1286173) (lf 92369916395560) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 1008916274136809516) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 7231871364596804927524) (lf 8389369947) (lf 8389369947)) (lf 16980598973)) (node (node (lf 15100813469) (lf 963883580894396494) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 1135023662652325972) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707745999584586399782) (lf 1892515) (lf 1892515)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (node (lf 303139) (lf 113260637323342) (lf 303139) (lf 303139)) (node (lf 47833655336967) (lf 1117012562409291866) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 8560226090190170095654) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3539279) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 954842293356625936) (lf 129204361715851) (lf 129204361715851)) (node (lf 12249124504285802479628) (lf 13154115652) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315742795) (lf 120958627840056) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 89619861700624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 9298140883638609985564) (lf 12550856883) (lf 12550856883)) (node (lf 120410819158163) (lf 7453367388276404027404) (lf 120410819158163) (lf 120410819158163)) (node (lf 2040037) (lf 7748569370736682729546) (lf 2040037) (lf 2040037))) (node (node (lf 85837127537679366701088780) (lf 95668450738220) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 67624059232307) (lf 963883575726948396) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 8707610890496253411364) (lf 53332555767837) (lf 53332555767837)) (lf 17249050813))) (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 117660831318102) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 12819005460) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8560136020396645777450) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3473755) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009381) (lf 900803493190008856) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125297806) (lf 1044949475577888848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389533805) (lf 111063291478076) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295474325) (lf 89620398571544) (lf 14295474325) (lf 14295474325)) (node (lf 12685090965) (lf 7379481348182792060968) (lf 12685090965) (lf 12685090965)) (node (lf 1531270608053633044) (lf 8707773006888699510796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880247) (lf 120960372670546) (lf 16577880247) (lf 16577880247))) (node (node (lf 121508719730837) (lf 7516741676) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 123152819290156) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 8560118002699601379364) (lf 139103053717661) (lf 139103053717661)) (lf 2105583))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 6420151563962208682000) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 12819136548) (lf 6107553867) (lf 6107553867)) (node (lf 16577781959) (lf 129753781469226) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3211625) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 9150485864056349065240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 6789140486433576091660) (lf 5436416017) (lf 5436416017)) (node (lf 16040911055) (lf 8707755023276515573828) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 1134999473396514856) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 8117333085738890510356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249018089)) (node (node (lf 1319063) (lf 927841589735833654) (lf 1319063) (lf 1319063)) (node (lf 138551150198940) (lf 7822257256844736544822) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450695248) (lf 8707755005684329529380) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658034801))) (node (node (node (lf 11342651527) (lf 3162439) (lf 11342651527) (lf 11342651527)) (node (lf 12416524455) (lf 981863889644126224) (lf 12416524455) (lf 12416524455)) (node (lf 5436432397) (lf 1062954527366152242) (lf 5436432397) (lf 5436432397)) (node (lf 108807751456828358694338600) (lf 8117450199120411656248) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 3020234769) (lf 1116978477548273692) (lf 3020234769) (lf 3020234769)) (node (lf 1008921229322158224) (lf 8707628891700623392780) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990835) (lf 127556503011396) (lf 1990835) (lf 1990835))) (node (node (lf 6107144219) (lf 878297596123529256) (lf 6107144219) (lf 6107144219)) (node (lf 8120639513) (lf 1116992771199516716) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 111060607123476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846250203)) (node (node (lf 2214830097) (lf 1135014320964337722) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1008916275210747976) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 7674674288259443916838) (lf 942183) (lf 942183)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3408159) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 981901280086278228) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 860277698176778252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3342675) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 1116971880479064080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 1062972120760156228) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 8707908139066776682552) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 927831143100301328) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 783718697226567720) (lf 16308986035) (lf 16308986035)) (node (lf 8929206034056162730178) (lf 8117450174931155845132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072789) (lf 115462277578826) (lf 2072789) (lf 2072789))) (node (node (lf 85837127663781805736230924) (lf 109964249595948) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11585104750433446215706) (lf 1135020364117164076) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389369941) (lf 7305676355290286866468) (lf 8389369941) (lf 8389369941)) (lf 16980484285))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 119859854573658) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477237857751474246) (lf 1062954525352886292) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1892455) (lf 8707746001783609655338) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 981868287690637336) (lf 7315365933) (lf 7315365933)) (node (lf 5436465225) (lf 1044950575089516626) (lf 5436465225) (lf 5436465225)) (node (lf 138554371817700) (lf 8707800054874742849596) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 3691192343) (lf 3691192343)) (node (lf 1548453) (lf 9150404808059149271080) (lf 1548453) (lf 1548453)) (node (lf 14295916693) (lf 8707800028486463782924) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 129757136912476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615939732) (lf 138551552344108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 138546787516460) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 7453331372673524531236) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056383))) (node (node (node (lf 1171591) (lf 3350935) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 702640709660016656) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 1044940127917113380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 107764085456946) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3375473) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1008889886931681304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 7453223273088327909388) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 8117477227315245695044) (lf 7584211049) (lf 7584211049))) (node (node (lf 1261038684137005078) (lf 927848736091652124) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 7010591510958326464662) (lf 927837185984806956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 101165002326036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315186360)) (node (node (lf 1269911) (lf 963877534855512118) (lf 1269911) (lf 1269911)) (node (lf 499769) (lf 954863184077553718) (lf 499769) (lf 499769)) (node (lf 12987084341976450596896) (lf 8707773020082839044132) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1056881))) (node (node (node (lf 11342651525) (lf 3457353) (lf 11342651525) (lf 11342651525)) (node (lf 15637881001) (lf 1134986279256424464) (lf 15637881001) (lf 15637881001)) (node (lf 7315628107) (lf 936853738202202168) (lf 7315628107) (lf 7315628107)) (node (lf 136904835899593) (lf 108863999754296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 7583670289) (lf 7379535384781250838556) (lf 7583670289) (lf 7583670289)) (node (lf 63227757764691) (lf 7453313345080875483148) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 8707908145663846449220) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 900812295390167080) (lf 12550643867) (lf 12550643867)) (node (lf 12416639129) (lf 1008908577555300396) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 115458653700116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 270361) (lf 1008916278633300040) (lf 270361) (lf 270361)) (node (lf 46734143692805) (lf 963883577471844430) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 103365233573926) (lf 1925349) (lf 1925349)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 116561319690324) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 12818939916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 7231952432688632627242) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 4094009387) (lf 9297861658262689251352) (lf 4094009387) (lf 4094009387)) (node (lf 114912858300615) (lf 1004418179181199434) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 107764756545596) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 981891930814890000) (lf 10537312403) (lf 10537312403)) (node (lf 8929061901273685835922) (lf 927833887449907240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 108861046964236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 129755928952906) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 116561319460908) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393259) (lf 1135023662652096556) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 8707628904894762926116) (lf 123709890978005) (lf 123709890978005)) (lf 1056887))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 123158389456992) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 860290893927120932) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 7674755355251759988778) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403915789) (lf 1134990677302935576) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 15570821224) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554371817700) (lf 129754989428796) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268893319) (lf 981891931351760920) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 927833889731887144) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 127552744914956) (lf 14295802005) (lf 14295802005)) (lf 1693423836756623464)) (node (node (lf 270363) (lf 954870335063883822) (lf 270363) (lf 270363)) (node (lf 8389107757) (lf 837765195719196718) (lf 8389107757) (lf 8389107757)) (node (lf 778331) (lf 8707709969688055742500) (lf 778331) (lf 778331)) (lf 1958111))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 6420223621556246741008) (lf 3825541159) (lf 3825541159)) (node (lf 129207314768011) (lf 860285396771553322) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500738633) (lf 127555295051826) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892706439) (lf 3252619) (lf 13892706439) (lf 13892706439)) (node (lf 7583686701) (lf 8043537106642709839900) (lf 7583686701) (lf 7583686701)) (node (lf 123709085573321) (lf 8707601870102859120652) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 114362363281476) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 95665028186156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 8117414150532183326740) (lf 67626072629275) (lf 67626072629275)) (lf 8389615675)) (node (node (lf 1237135) (lf 107214598438966) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 1135007169977909302) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 8707800041680603316260) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 17249018081))) (node (node (node (lf 13490266257) (lf 3293515) (lf 13490266257) (lf 13490266257)) (node (lf 58827026571307) (lf 9150368766067990708240) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315529797) (lf 1044940129259290680) (lf 7315529797) (lf 7315529797)) (node (lf 1117020816129425608) (lf 111063023042616) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 925713) (lf 7600959364060951412764) (lf 925713) (lf 925713)) (node (lf 63227623530515) (lf 8560117989505461846028) (lf 63227623530515) (lf 63227623530515)) (node (lf 2040051) (lf 114362497499206) (lf 2040051) (lf 2040051))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297241) (lf 927851479636181036) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057755) (lf 8707854076080038838292) (lf 68725987057755) (lf 68725987057755)) (lf 14020102025498287898684)) (node (node (lf 794657) (lf 1135017070347386952) (lf 794657) (lf 794657)) (node (lf 1026930679425286276) (lf 963886876006727764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 7674728331454972461094) (lf 1925351) (lf 1925351)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 1062954524816015372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 8707691958588081111082) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 9150341748868272947224) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 1062960575552520266) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 108864268189756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525703317) (lf 107212048302096) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 1008898681950535720) (lf 1548467) (lf 1548467)) (node (lf 46734814781461) (lf 7748542315054057996300) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 127557308317776) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638221) (lf 123156241842220) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 1117010363385823276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 7231952429390097743908) (lf 139103053766813) (lf 139103053766813)) (lf 974959))) (node (node (node (lf 1351813) (lf 3326259) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 136352529055856) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 909832139095752740) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 8560226092389193351210) (lf 15638257863) (lf 15638257863))) (node (node (lf 85771571798148) (lf 3260771) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218744414351) (lf 9150404799263056248856) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 1062977068226936936) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 7748524331441874059332) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 11437512781245968695318) (lf 963862686750916648) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12618104422856248672278) (lf 8707908114877520871436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693423836756508728)) (node (node (lf 221199) (lf 95668451278894) (lf 221199) (lf 221199)) (node (lf 12685107357) (lf 981880383795314734) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 8117450188125295378468) (lf 1827035) (lf 1827035)) (lf 8658067577))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 7046766629) (lf 900799095143497744) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173196812426) (lf 891817741525762098) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500509225) (lf 7305793459875714990136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389081661512728588) (lf 3449251) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 385041) (lf 900805692213264412) (lf 385041) (lf 385041)) (node (lf 123159329751240) (lf 8707610877302113878028) (lf 123159329751240) (lf 123159329751240)) (node (lf 7718199347) (lf 115461874925636) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 954863182198259756) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 107762072190996) (lf 138003542139091) (lf 138003542139091)) (lf 16980599003)) (node (node (lf 1826959) (lf 963872585778118714) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 9150512912042392404040) (lf 680003) (lf 680003)) (node (lf 843877) (lf 129753378816036) (lf 843877) (lf 843877)) (lf 3219847))) (node (node (node (lf 900812294115606660) (lf 3408207) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 90068884478223274941366282) (lf 8265042144118633463824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628101) (lf 12819333180) (lf 7315628101) (lf 7315628101)) (node (lf 1117020816129196200) (lf 114361557975096) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 14161207443) (lf 14161207443)) (node (lf 11289668611578869858322) (lf 8043735265026314502172) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 120410953392339) (lf 103363488743436) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582629) (lf 120959567364166) (lf 16980582629) (lf 16980582629))) (node (node (lf 33537050976269) (lf 92366493474856) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614182553) (lf 109958679560236) (lf 136901614182553) (lf 136901614182553)) (node (lf 6241869853) (lf 7453232293481722200100) (lf 6241869853) (lf 6241869853)) (lf 139105067180253)) (node (node (lf 10805780625) (lf 963883583041880142) (lf 10805780625) (lf 10805780625)) (node (lf 47834058006599) (lf 1008923971792142422) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 7674737338654227218470) (lf 1990891) (lf 1990891)) (lf 3375385))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 286725) (lf 286725)) (node (lf 319523) (lf 113262784806990) (lf 319523) (lf 319523)) (node (lf 56629748359175) (lf 1117015860944175200) (lf 56629748359175) (lf 56629748359175)) (node (lf 1597603) (lf 8707800042780114944038) (lf 1597603) (lf 1597603))) (node (node (lf 2885787659) (lf 3162451) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 963849492611383312) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249124504285802430476) (lf 14966882372) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315742763) (lf 127555697705016) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 107212047745040) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 9298167905236374257692) (lf 12282388627) (lf 12282388627)) (node (lf 133605361377491) (lf 7674728317161321299980) (lf 133605361377491) (lf 133605361377491)) (node (lf 2040021) (lf 114362765934666) (lf 2040021) (lf 2040021))) (node (node (lf 85837127663781805736280084) (lf 107214061027372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 1008919572671741996) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 6789167521225479897124) (lf 8389402717) (lf 8389402717)) (lf 141304224653533))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 14966489108) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876165) (lf 8707709972986590625834) (lf 1876165) (lf 1876165))) (node (node (lf 1946296333) (lf 3490139) (lf 1946296333) (lf 1946296333)) (node (lf 3020201997) (lf 927825091356885016) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 14094426194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194605) (lf 8707773033276978577468) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822122132367603810436) (lf 83567380365336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548473) (lf 7600842277067709333544) (lf 1548473) (lf 1548473)) (node (lf 121510330785989) (lf 114358605185036) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 127557442535506) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730829) (lf 13087146028) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124077) (lf 1117015860944044076) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232520916) (lf 8707691955289546227748) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105535))) (node (node (node (lf 13221666949) (lf 3326265) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 6715299469142098378768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181295691) (lf 14966620196) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 8707908131370195288106) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3342697) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 927825093638864920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 6936714439023520940044) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 7674755369545411149892) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 819750793317302316) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 97866467393556) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249018041)) (node (node (lf 1319055) (lf 927848737836482614) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 837769593765707830) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600452128) (lf 7748542328248197529636) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658034785))) (node (node (node (lf 10268844165) (lf 3293511) (lf 10268844165) (lf 10268844165)) (node (lf 15637749927) (lf 1008885487811002384) (lf 15637749927) (lf 15637749927)) (node (lf 6241738821) (lf 882810542673657912) (lf 6241738821) (lf 6241738821)) (node (lf 108807751488355205353373736) (lf 8560172056890246201400) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 7583670313) (lf 6862972507520915324956) (lf 7583670313) (lf 7583670313)) (node (lf 123159329702032) (lf 97865930522636) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 129755526299716) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 819747502097350696) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 1135007169977434156) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 8117477200926966628372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250171)) (node (node (lf 270365) (lf 927851487487967304) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 1117002666804641864) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 101166210285606) (lf 942187) (lf 942187)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 1004392886252634124) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258181) (lf 129753513033766) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 1134986279256981520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 13289119814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 7305793462074738245692) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981046450943836164) (lf 927848735286345744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816619585683) (lf 819747494782402600) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 8560172032700990390284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1876181) (lf 8117513259410799607882) (lf 1876181) (lf 1876181))) (node (node (lf 86322065875085) (lf 113260637044780) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648939) (lf 963886874261880876) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 7674611236765148987428) (lf 6241820701) (lf 6241820701)) (lf 16980353213))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 1117012567442522202) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237857751474244) (lf 860280998322323492) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7449944167) (lf 7674737340853250474026) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234829) (lf 1008889885857513496) (lf 7315234829) (lf 7315234829)) (node (lf 6510223439) (lf 1062964973599031378) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817700) (lf 115461338054716) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 5838675991) (lf 5838675991)) (node (lf 1548437) (lf 837761897184313384) (lf 1548437) (lf 1548437)) (node (lf 14832804037) (lf 115458116829196) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 129757942218856) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 878301994572759086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 1135043453861691436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 7674692301558441803812) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2023663))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 6420169578360718196752) (lf 2751782949) (lf 2751782949)) (node (lf 129207314800843) (lf 1062954526426628132) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 108863597101106) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3441009) (lf 11745222795) (lf 11745222795)) (node (lf 3154485289) (lf 1116976278525575192) (lf 3154485289) (lf 3154485289)) (node (lf 53331750363153) (lf 7674584201973245181964) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 8560199085085080240196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038684137005076) (lf 954852741669879836) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 9076653869361651925158) (lf 954858784151683116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 8560117993903508357140) (lf 51133398278219) (lf 51133398278219)) (lf 2056315)) (node (node (lf 1269903) (lf 981891933365026870) (lf 1269903) (lf 1269903)) (node (lf 466977) (lf 963870383332311094) (lf 466977) (lf 466977)) (node (lf 141302345474257) (lf 114360215797796) (lf 141302345474257) (lf 141302345474257)) (lf 1056865))) (node (node (node (lf 13490266245) (lf 3490121) (lf 13490266245) (lf 13490266245)) (node (lf 1044936279962468516) (lf 7822203192758487072784) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241738765) (lf 1004418177973239864) (lf 6241738765) (lf 6241738765)) (node (lf 136904835899561) (lf 8560181064089500958776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (node (lf 335889) (lf 8264979100320919928860) (lf 335889) (lf 335889)) (node (lf 47834460741651) (lf 7674674273965792755724) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 7674755370644922777670) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 900827139132686376) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 102262098051116) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 120956211920916) (lf 1810525) (lf 1810525)) (lf 14020102025499227553884)) (node (node (lf 6509830169) (lf 1008916280780783688) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 1008919573745631310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 8560136018197622521894) (lf 1990885) (lf 1990885)) (lf 3440913)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 1117009268907638868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093634) (lf 14966423564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6778560549) (lf 7674674290458467172394) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 756688303235072024) (lf 3020251149) (lf 3020251149)) (node (lf 131405666967755) (lf 13557555274) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 8560172059089269456956) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295408787) (lf 1008895936393117712) (lf 14295408787) (lf 14295408787)) (node (lf 12685090995) (lf 954855485616783400) (lf 12685090995) (lf 12685090995)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 8707908148962381332554) (lf 7986896951) (lf 7986896951))) (node (node (lf 121506572230797) (lf 117660831105068) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816351084699) (lf 981902372551442476) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 97867541135396) (lf 139103322218715) (lf 139103322218715)) (lf 1056879))) (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 1117015865977405536) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012103) (lf 882810541331480612) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 7748542331546732412970) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 3539297) (lf 79174300680324) (lf 79174300680324)) (node (lf 59927477723149) (lf 783709905562746904) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434569) (lf 15571083368) (lf 62127843434569) (lf 62127843434569)) (node (lf 16913375460) (lf 8707854098070271393852) (lf 16913375460) (lf 16913375460))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 8043735271623384268840) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 129751768203276) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693423836756623416)) (node (node (lf 270359) (lf 963877534318641198) (lf 270359) (lf 270359)) (node (lf 8389107741) (lf 900815590502498350) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 7453367401470543560740) (lf 778327) (lf 778327)) (lf 1958079))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 756683909751963664) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173398212802) (lf 860288695306485802) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 103366441533496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892968591) (lf 3375481) (lf 13892968591) (lf 13892968591)) (node (lf 385065) (lf 756690506821730332) (lf 385065) (lf 385065)) (node (lf 114912858284177) (lf 7674593209172499939340) (lf 114912858284177) (lf 114912858284177)) (node (lf 111225898279995991999184976) (lf 8117504248913009967172) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12416393365) (lf 981891931620196380) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1116988373152940076) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 7305793440084505690132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8255135803)) (node (node (lf 1564823) (lf 1135014320695902262) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 7896134315027861192776) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 115459727441956) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304157634784))) (node (node (node (lf 13490266265) (lf 3342667) (lf 13490266265) (lf 13490266265)) (node (lf 32438747488267) (lf 819734304535265296) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436383245) (lf 1062954527768805432) (lf 5436383245) (lf 5436383245)) (node (lf 1117020816129425576) (lf 8117477220718175928376) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 11216124825265393434640) (lf 900805694897848348) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102158438002440724053245970) (lf 8707691942095406694412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980533461) (lf 8560226107782356140102) (lf 16980533461) (lf 16980533461))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 14698111115) (lf 14698111115)) (node (lf 12416524441) (lf 954873077803057196) (lf 12416524441) (lf 12416524441)) (node (lf 53332555816989) (lf 6789149506826970382372) (lf 53332555816989) (lf 53332555816989)) (lf 16980599021)) (node (node (lf 10805813401) (lf 954876381639639118) (lf 10805813401) (lf 10805813401)) (node (lf 8412670170696942895236) (lf 8265123246295321624660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 107763280150566) (lf 1990887) (lf 1990887)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 117655261069347) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 860277698713649172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241445) (lf 7231970447087142141994) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 783709901133545496) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 1062972121162809418) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 8560181066288524214332) (lf 1941613) (lf 1941613))) (node (node (lf 10268876933) (lf 1135014318145765392) (lf 10268876933) (lf 10268876933)) (node (lf 1466533) (lf 92366493286440) (lf 1466533) (lf 1466533)) (node (lf 51132995510293) (lf 111060070252556) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 129756331606096) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682637) (lf 123158389325868) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 119854284357676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 7305739405685070168100) (lf 139103322218709) (lf 139103322218709)) (lf 14093889000144529899614))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 100617059360903) (lf 138551552344176) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 1004413778584485924) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 8707800044979138199594) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 837753101091291160) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 81373255860236) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 108864805060676) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 878294296783290396) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968597014) (lf 981877085260431400) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12618104422856248573974) (lf 90169885884436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130793)) (node (node (lf 188431) (lf 107214061568046) (lf 188431) (lf 188431)) (node (lf 16980091067) (lf 1008901981559586862) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 8560172045895129923620) (lf 1827031) (lf 1827031)) (lf 8658067569))) (node (node (node (lf 10268844167) (lf 3195205) (lf 10268844167) (lf 10268844167)) (node (lf 57728185999397) (lf 927820693310373904) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436432453) (lf 1004418177570586674) (lf 5436432453) (lf 5436432453)) (node (lf 108807751488355205487820872) (lf 7453367412465659838520) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731956877) (lf 3473785) (lf 9731956877) (lf 9731956877)) (node (lf 925743) (lf 963856087935975452) (lf 925743) (lf 925743)) (node (lf 1008921229322158224) (lf 6936741460621285212172) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023667) (lf 8117513256112264724548) (lf 2023667) (lf 2023667))) (node (node (lf 1946378259) (lf 92369915838504) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 963870381587218476) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 8117450179329202356244) (lf 138003542139083) (lf 138003542139083)) (lf 16980598971)) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 9298086864632337252424) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 8707854084876131860516) (lf 876645) (lf 876645)) (lf 3285391))) (node (node (node (lf 900812294652477572) (lf 3440975) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 90068884532266470469812234) (lf 900799097828081680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241689613) (lf 14966816828) (lf 6241689613) (lf 6241689613)) (node (lf 1117020815994978472) (lf 8560226100085774745656) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013756563) (lf 878287698908119056) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357227327522) (lf 8265096193911231774748) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 133605092925651) (lf 8117414146134136815628) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980582613) (lf 127556637229126) (lf 16980582613) (lf 16980582613))) (node (node (lf 51129237020685) (lf 107213658914856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116994424628641944) (lf 1117002666804314156) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605853) (lf 7674593222366639472676) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180221)) (node (node (lf 15100813465) (lf 981897981551394894) (lf 15100813465) (lf 15100813465)) (node (lf 56630151028807) (lf 1117010363386036310) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925315) (lf 7674755353052736733222) (lf 1925315) (lf 1925315)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p30573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e161e48f8490eb011c43a50478296411645787ff91ba1ffa164c2430492190c164480d901a0702821c03507dd227645a889c90832374420504180aa40ec123503f8c460fe2161c7b90586077a81ec05d0c92107a81dc0d3019e00b21f7c3d707dd40e600c85f1017940de2fc8021048d40d61e48721026e0d42819c5b30f9e1722818c59f0bad40be3e785850216406c7e5902aa05b083401e90050bd602f2815c1e70752058c0c3502982ee031c0ef48978f8e16dc81384eb1142228c47a88ed1156225c2e481b70a79202642d8808a04f059c3ab84eb0aad40963af839c8b9b16cc2e65023879204dc1a6502182d200b280fc1e90b0a16cc3e385c90e6b1cd480ec8af11b7237446d501b8b6607a42c285c895330d8c1b2835d15313fa631f8676965b18ac7f447fb87ae00d408687fb07dd2a765968a9ca0330f8c34d8608a02f17e40108248873f0f1c1cf5015807a014403c501383fe175a596c36106b62cb255ec04907f12a7655e83591539404600c802100f1403e8019004a01b007403c500b9bae14646dd5009862a00b414081750741401e3d2868b0f25401602882488a1b16f42df850ca007191c32187b88603082c18050018ebe0e7a288c3e50a213ffe31280bc9ffb25c41b0892e9ff7083c31f824487430f1c1d04ff9878e1d7c1d04ff78d3602741474ce58b46139a165c3cb0595337e6728cdf05323402672c2ad052a33927a4c2ab1e913fd630786649fe70b1c7f8c6c70d861822690cd211fe234342348d3a9fe334847f884671a213fc62368d219a4a348423e8d049fdf1ea43d0874c9fdb04e42a44eeb88de11ac7754feb8412022c13f4861915221823fcc8a90ff11fee431884d0ff53fa602480bc8ed717d42fb876a9d8f192476344a58b76136406684a49fcf032c0744fe58f860f4a7f1c6150d0e08240438f8704fa3f8641488149fbf3f243e887b88e970f842e085bf083d1d0e3a1874b0f7120d6045827c8fd3239441a47e78b66225444c87e90fce22ac43f85cb0372124a7eec1030a293f6e30f80bc9fb30f8402b80d7083d3f5e1a18ec69fab3b542408d269fa7010c05e4fd1812611627e7c5bf0d6e00b40b481de9f9b16cc2e581851f9722b4402c8ed10093f263ad87590c11089634986ca817b083411240b98172004c05e4247841e091a7a8c09308b53b1e1078f509a37346c76d8fc11d8d346e68d846b08d234b268dcf0b0902346a7e3c69708b6115c01287610c113f163ae859d0f253f0e0b285589f8311c42348d069ec3170406b8f609f7f024c22e4fbd87c20b2c252805d083d140e3b085030ad13c867908edb08fe34b2790c47d0906341a76bce070902335a694cd291e42120476b4fbb8c323ee634786b09f6f215c459c8b511653ed602080f300593ece2dd85a10bad06ce2de83c70ed21ee20d8c1b1038606ca10ec6110439102e31b804b08151f863f0861b1d0d3ec626d85da9f5f081440a821c9f5b069c05d4fab840a08727d4c1a301753e9e44a88f50ff93e962f885eb086a106a7d1c25d1b453e1e102802f1f0d3e862358e749f3f05ec0874f9d83ee056a7cdc0e51cf93e6623e8e849f2f013c02680111f223e561c981de919323544644f93890233c27c8c19d01c602ca7c6c2bb1c311f867c686291b46189c7318037040a1884744860b0fc2097410e4f8d8c4e398c3108f8d1d113e3e12e821a9f1b11a42408e75012633c23f0c6271cc61f846a6847d090211d47428cf11cfa068c0208f8981ca02d23f0c81d0fc221843138e631f123e2e2348e749f13189c73185f10bda3e2c7c4845c9f1718a46d186271cc600dc1eb861b1d0e182c2f885eb07de11d421084251cfa39b424a805308353e2628e851f1d0a156c7414f87856a087a7c2c72b02860d427c1c4291d0d3e060aa815103bd3dfe39581430a913df60f481c10b92202c47a88aa9ef7043c7bcc81b0fef232c3fb4f778382228c476880c9eeb1cfc3a287b89ee701141fa4f71825e1c4c7b7c14d0e763db640088b511c13dae0e381c505961ebc1a94f69825a1c5419f873b107e23d446b4f678eba15a2041c0910165020604180110101176e2dd85da9ecb0f8c34d809d08b503ce07a80f303bd3d8e3c686b29ec31b242524f5f87960b227aec5c10d9212a2462cf5703bd22262e084a490e33d540ef48679152219a432c8e510e11f6e3ed8864800f001c0008635046121d61ef88749053239441448478272077a3f2c7e5108d1f7e3ef88888fbb1f74462483b8fbe20ea411c82311ce20da7adc8e7104521d6313853507f10b161e582c490731f8443a482b9046239c415482191ca2082416c83911aa20b23f8c8d30fe13d660fc80b103551ade09e814100591ace35b85ed0d653d5e09f813b00593d5609a813300593d4e3ae816f0ad13d4602e82489e9f0184034802c9e9b0aa4153829319c93d2e6ee82af19a13d2615782971c4d3d1e73185191d053d1636a86d31d193d0e0e281cd035d3d060b5816f08b93cfe79f8e7b0902397a79fc47108d639a2748c4811d213cf60e381cf035d086e102821a9e733ce44df82dd12392a065ec8a811e772f942648a7e9503130426284ad15012f6626184c709622f6279cc2df05ea242279bc05500b2077a53ac2df05ea29d279ac04507f13cb679a8d3708fe3cb279ac48108fa34ca799c1f507a5) (ReplayFast.packedGroup 6 0x40ea871c881116143862c181ef1f2d437e0a1854a9f2f41247cb87709f7b1f047de50dda0760b2a86dc3e507c6159a86cc0d70595435e7b08ff71f9922164078884a1ab05cc0ef50d1846a0b1c16287af21a1434e11a82cb21a307541a94fcd81ae3f32867c03b1efa00b2866cf7d00f1432e7cb9048a19300fc1f950c78d3622220a7c1e90216053c80d50c587d23b52861c16f0b3206ba860c0c701d142fe10090bd8fa6176a85dc899115d06160858184a173228c4565085a10a0fba832c7d320c942de0e385daa16b225445585cca0b31f4c82c50b382d205ac7a750b181623f3a857c16902d600b2856c17103bd42ae09c854aa15304b40a6487d914621f2853c16d1ff142962e6814fa08a053a851c7a30f521e4a391c7230f71428622286bf09211ba637487b88ccb199484fc7dd102d427642b88b30b99426e3ec8815043d42660b183a90311425e457886b085941d61d89074a12b162c3e084f6a1271eac1d050918d220a2a423c5bf108d423e465885090db21b4458508d82320444016508b91062302844c5cd208a0532843c2c505961b0c1475085903e218a841c757088a1562813c3d3204e0532840cf5706a541fe0628492a0fb1da42b6507b8ada15ac83cc4fd0b6141de1fe8719026214fa83ac1630b1607a44568805014e0622478c13706a123be02080b486271d8c0b8831307451efe35287bf0b2605943a984450ee623bc2ac4809901223c2839c757071941c609b8352a0df0144123506d851a0e8a7decfbd09ed41ae31f8246a0d3188c1f85067825e0532832c1fb0b461762831c6bb09214186324841ca0bf1d4c2ac48ef90de23ba82ec1f7023a06aa82dc0cb1ebd41662d1900ea0af3f2c0c450559f6e13da829c13702b53f8e3e78fe2a0a3024c05d504f83123f2c27b504d8d760ff42494fb183fe3ec2820c2010bad40c626d90298402176a813c80110ad403e0fd85d6a0130ff42164ff39efa01f27f1c3611e653f363648f5e9f8f032c03e4fc38c7e40127e0c8af113214f27dec7731f2f232c4564f918ade175a7bec04d009e077a7b5c6190ced07060e088c09ed3006c03c4f218ea622a2775c8cb0ee934a61099008953b0f2c7de42c387960b0a54cc5b31ef923ee00d8f968593083c16448978e26225a47cc3cb1fe523de107900e91eb07a47e648f3841e41022e4c7c70b9123b61af8f6891d73c8469448e78b7640c2472c5bd205123762da902691ab11c477548d395322a7245ac2b51fc520d63448834915316d47e148a783923daa10ec2050439216e2318fc08b9700e47c8444d87c63f1a17ec20b05f9085e102821684f7082413d427f841209fa13ec20904f90f6e1ed844c89ef16cc2e54233840e08ca117c207045d08c61038230845b081c1164219840a086213cc20904f1087e102821e8607082c18142ff84160bfa206c3dd09ed0f661ec840c89f70f7427d45598b6a1562248c5b90921203e42d880e90b3216c42c484590b621120e0c8b50381201e45a8806910722d4441486f916a229a3f9c8b50fe5213645a886e900322d4400400f909a003a40fc84d103d20f6426883c911722a444548d191a62342440c8d3110121b6469886c91272374449489991ba2262435c8dd10d5232e47688ea914723b4451489191da224243cc8ed10f122f647a88bc8fc723d43f148a191ea228244ac8f5112921ee47a887a909323d4424483f91ea20fa425c8cb10951fae46a87ea9067239c41948b991ca22e23ecc8e50fb1221e47288868f3f23dc3cf48c191f61e7a45fc8f90f3d22f6479879e8bd322f42f448bb917617a245cc8b90bd1204e46085e8902322fc2f441c190220702407c8130381202e40781c08fc7202c0e0400f8fc6003a3ecc7d9001d412e023853107f1155e2da85568a7b16dc29e453b8b6e14ea29fc5b70a7d123e2dc848e892716e424944f987ba13e2824c5b30b9117162d985c48b8f16cc2e3503f87be40fa819c1f5206540b6131902ca04b0f1c8124f678b7a3d9a80ac2632029404e2dd9012a00f1eac8035005841e401279ac3df1e692af61ef8abc9fdb16fc7f6501984224062800c3c720013f5e3248fd69fd71a247f54fd187c63f427eec6ef1fb93efe1f18fbe9f0f18547c34fb383f63eca7d2c0531f493d461f18f5088170f642054f7387be3dca281c5bd0a053d4e2ce8f52858f0f2c16342cd87960b32254c5c109510a261088288851b0844146428b84220a2a1fbc3df07ed0fd61ef83f48acb16f42b243f387be0fca1fcc3df07f10fc61ef83f088b30f8c22c445787c6115a251c5c1094512862e084a0894f1704253434f87920d3a1a9c3c906a50d561e4835487470f1c1d1439d878e0e721cdc3c7073509261078248848b083c122424b841e092a147c211051d14561f285148a1f0f942874243841e090a20ec3e1083915362df854c8a9716fc2a545498b7e15221a6c3c906990d461e48350862b084c18a429184220a4220fc3e1083d106e1f0841a882f0f8420b441987c2106222dc3e308b511761f1845c8a270f9428945458b7e15122a3c5bf0a8d175e2dd85d68adb16f42b645698b7a15a22b3c5bd0acd15ae2de856a9e830f8c7a045d58b7617522e9c5bb0ba517662dd85d8a07b0f8481e501786ea40d27e9c6251fa514361f2850c9fef08447fb46078c0e405a7bfc5bf1efd)) (q (ReplayFast.packedGroup 6 0xcdc1b4427998c200dc30b8cad102a1fa441491a104f20a6c8be8c2084f309e4610919b1876308c2348c2c84f30e0c8d3827b04f2179c0068302a34f0aec20851a58c4246028d0c0370c2e32b440a87e91052104407691a105360e0c18185e723470aec13d51a1a2fa3162409c303107a204a5b9c3b716e5467e11785e5060146764108230996b32d48cbc31f188932d665a8617190532b66568faaa32b008c00a80b6a327006c05b4f9f802a008c05a4cb58642309465a8c83230630547cf851d194d3e7e208803704a23eac40e87f91f3d31e60758c789f3f00dc1e383c90dca0c548c980eb1f3d464e01c83c707920c547fdc023017532f63c886b4996b0c646384caf8c3219d2656c24f0821329618c826e98770f1c1e586911875324e15a821a991f207c10c4c8b8daa198a644c6330cc53206371851098f70d6c52d4c5186b62d1a208cc5107920f2c20882671ff531e61e383c9189b1b9418a4c37834602d2316c6190d611046628841104c645ba208c4110c5a3134308860f186d313664486171899319e16e8b0c98cb17d43564c638e021aca62ec6210e2217f43564c5b8f161ab2316cc51082218b41e483cb00a2092c624c5eb188317d43584c3d825e448c618cf6d029530be310878b0e21306e01b8c1b1f5530ae37180f90a5a144260fc51707dd306e40b87dd22e930368428faa8c5b46446068c1b1856014461883c90796090c125824d0c5a307c61b8c8b187a465c10c4c1f878e0f241e5824b0bee0c5407b8243049a460c60f8c4f195e30b401b821d0a3a421260fc3c707920f2c12585f7062a03dc3168243049a460c6178c41183e147401a83ef232a217a618d19107920f2c62d8c5d1862319401b80510486093410e824d0c66465a61ecc371916316c159831d18f130ae6158c5b06320c7463383cd18f130ae8c8842518ba45bc1328c69063a0f3463d4c1b878e0f246448c93189a32f4631803723061b9418a8321195a0c7400a80eb004630ac640851d0566087c40e87f910c2043c1f7848102f6108c60d80b501ca3292606cc0d196930ee0488290981b30346418c3b1971291e523821e987730bc126916e985f00dc61791910552086c40b87dd0da2198c2128c8e985f0f241e5862d232530368c883c9079630dc61d8c4f084a45bc0288633049a092c36885f70cc6230c6068469187930361eb820b233630bc34388b90dba31041e483cb08fa12046248c0d0a52156c049851308ba00742fa824aa3370f1c1e591998d3602741485197902e46563ee86d10cc51046628841107960f242f5919380a2092a650c8150431291e84f86628f5b1f647d74665913a14fa208c41118a114ae308866504391046208803f07ea10ec650441386ba291a208d173007e12ac1fa84112326104c3d681d10a5614bc2b451938a5e32c42308c96a3230f241e5918f8c920174125441387920f2c22b84590bea006c12544118f6e076c1e483cb094e1044209824aa31b1a3c7df518b803602d28c4c053083946163139184a30f1b8c38851858a5e3cd28c1c3c70792040c3778314a3031a3c356517f807e0fd2416c003000a09fc4168302a2fb0f1c1e59176a2f70d6c5b25179878e0f2c84847eb8fd620628bbc09105113de6019810d1ef23eaa8bac4250c663fd221ec03f087a0fd28b9c03f07f13f0628f851d1f8240ca8b8c12102b545be1e483cb22db0144121516b8eaa22f28b4c83f109d1bb62fb841b0dd9459e108820f058d1bb6285854c8dd31bb437447738eaa1dca8b2c033042d458e3138f72a2c31bdc3848ff0a2bf07fc09c85d722bb1e8c2a5515b8f4a176a8acd049203a1cf28abc6910d5945562408d5ca2a71c4c097853e8f2f030c44d8895110222ac2498797099d45460bc87690ad13e5e3e08f968193031c064802ca29f16843ea900ea29b05ac0b4914b80ce017c01640a3814605840c4438b82c61d541c551498f9e133e0f984cf0b99451e38c8131067d45162c58188a28704bc389853ca283207c409479d915e22c446d88d10e761e7436b48458b9a44cc42288b6a27f3d5c016830706a144f6185839e9f6b02441088fb4a277024405d513983d205942bb9057a0ae412289bc35f224144d65b1913386be04b438a833e99a70abc1548cd2a2630abc1548cc49e5b33dc1538da69a4337841538d3c91ab348446a8f2d1d95060e0c08183197d44be389912311c222cc44e85cd036e14f2896c14303bd44ae7fb82110ada02640b9828f0bfe00b27a5cf4b22530aa41538d36a24f050c2a64fbd8ea63ef2892c1ef0299448e3898736a24304b4884511f82d206a288ec10101fa077a88dcf151a6e11ac77346a78d4e1a945d74b058b0e16242b98b04a23310ec01f807ea22f2ad43528ab0a22b1aa43538ad0a22704940d451118d4a3cba887c6a51d6944367968ee2a21710ec8644b018b0e16242c08b00a2131f1c844c1ef2111441e0b683bd035144160fd85a10ba9440e1e3816d03bd44060b683a0a18f0a3436090c6a1ff1b2406b84a6a1fb0244348828ca14f0f0485350fb8cfe2f64603467f898e12bc5f8467d8cfa17ac33f50f981a608fc16550f7807202ca87ac4fd0a91436636490d8a1e70b140ea8354a1e31a6414750ef8ea61dca876c14d1002210a875c03b00f543a609d834ca1cf0b141408f56a1cb3df403d430f861e) (ReplayFast.packedGroup 6 0x4fe09f823a86e304dc1b8438b87620e2a861c1fb218542560f49094906b1f4c4734209841220d2799c7cf1e653f6e01e8fda9ea716f47a9520f8386073c074520d8c6618d46fe520b8842198c31986351bfe37f4218846b1be9482616882d712bd481e043868704f923ee048804d00a223ec902d0870511480e2b89032992b183c01b8c94a1bf1cac86f463b8c7218ec3dc427b84a209ea21ec61d0879480638a833ca3ff02440468f5ea3fb13dc8718492a3f73cbc6448f00a3f305bc2b451f783f617528fac5f90be219d28f9c05b083147c60e681c503551bb600e813d0dd947be1368080a3db190420d51eb80ae077a262c4c1098a130c545423b84760d4a8f4c63504613f6e1358fdaa3cf170406681de9eb307347ac51e583da052a8f0c20f07c219247e449338aee4122498c931126618228edc5851add472e34d809d0b3a11728d3c6c10c113d660fc81ab1eb202bc7aa50d58e161be47f887b90d3a182432382cca1331b9438845618136158422e504381220a3a472c1fd11ca452c2de90d498df05946374fdd91ba42e42e34c6f83d2062262fc1e72131310e17582f514cd303e3e3912290c71f1c0f790b52285197e2129042806b00d432f8c170aa632cc2378c992372120c65d465f806a461465991cb08c3326431384612386328a01ad1db0b7a170432691c9190e00d42988c0f182e32ec23483679fa2326201acc870c1e476c8e491a7006a0fbc431881f06ce197c7ee831f18be03bc621821d04be0c646374c5fa34e183c3fd465fa3b60d9c64391a72392183c3fd80eb0cbe03bc0768c5e8cbf16fc2de85158dc614521b3cc87234e476c8e4860f006a0fbc42f87dd23c2327c32f866306ce31cc194825d188d478664391e119661b4465d8467237232628f0d1db18a60fec32691e1088201443da81dd0b7617043688cbb0c421e2c35684e30bea1a4403a8f5f048d47862dd85c10daa475626e8ca29ef700cc7bd8faa89bf039426f51398f8e44e28e2c26300f94706134807e966712c459951a7a34e145c8ea51a7a34e147464351a7a34e145c311803f23820fcc21d8c991946118c65d51a78a2e00fc81f91c11e6a326460b8471197523be0d088ee8d030f0c05c420b8fd2082c45c83030d02469a8c6cb41096a2cd2825c61104ba322c7d7d09f1f55325612f8faa9897081440988b9000a3eba61fc265200930e62fe85ef0d69303601b8c0c981f309c82585310b7a3254607918d10ea471461f8c3908ce312a8ddc091051932ae2df85c1236d325664a8c2710ea321a64ad1e1196e184461391bb0a6216f401b8c171f56463440e886107de471464a8519196532566558467192946ee29691baa3c3097465b51cf8c463dca645c61104ba322a8e4c425190d46f631a82bb066e08ba825c331184d323607886dd102514c629891b9191a309a286c5290a19323665d8531191a12046434c9f8c6a18cc8ed4c8d8a6a4702298d1cf184e412c29891c9193e47848de8c8ca3c316ec2de91e0a39311c464c45318a624722825d04b23913e3e0178611054e3e3a55ec62b1579478e3f482fea3c306942d451df834a16ec2de85330b554776348828ea393321c2358c988aa716ec2de852f239246f22a8c885092107062a985510381476e2df85c118a640f464851d98076055c13291d780a201fa8eac50d1951474e308802f043d47462a78368a39f32cc2378c98991b11ac64651cd8c421e348ab51cb8b7a17047e851bda30a16ec0e581d30b7a21d48de51c98f1e169a80ed01d0e75471e2f6828e98cb17ac63251c58f1616ec2de85330b4d412e311904aa38710ec8bf45ab8f1e16aa8e0c5bd0b82116422b80130bda0fe28dfc8db0e753f762df85bd1fb946ee2df85bd23751436371850ca37b06a42d451bb81f2143a7eec3e51fb946e62de85c10d1e115a8dbc053083146d63e08774a3671b6c3aa8302a3631cdc80e9048a35f083c106826ea0c3017483051ad8b66160c2e491aba03a1cda8d4c3bf20010dc61b88352a34f0e0414751a5809608c28d0c63d083532b61588caca33f1d742b251278d221ac2656c17d1ef6087a62ac68f08b530ee2fa8246985b1a6c22e4c29a13e086a611c5a702de16c260ec34304912f1626c841a97630f5c10d43a1813602741d04b6b8e56449a416c053083d1786078830305f6087a115c82d0bc2086440a88290fd208aa416c2ff105a20ec40d82168ff3178410f47ad849e086a1ebcf5b102d08ae17f82fd0bce003413f4229988a32d41148c83045631f401b8617195a20743fc881518c2309428b80ed021e060465887e90a52329c36e83a9060508ae6418c45196a0c9c60a87ad045630a41eb84671842308a3d6d17d18c200dc2088c71066e0944076841104f2104415d8c5887af30a423e8c2c845308a464142fb8fd2205213cc279102a3eac2f085dd0602208c117427990421fa48cf422984f2311465a8229182909de2348c1c84e71f8c4274229845209cc28f8c2484e732c4115c1a7078e1e3c1e24229845245f462a822b064e315a115c41107920f2c19b8bb105a22d72114cc61052609cc20883c707962dac5a782fb04ee185c01b83d7040e08a411587ac84e70f1c1e483cb178a2ec41398b5c98431e348d2436981e20da227cc617006e087a1b4c6dd09f109e663e8c15188a32d413c8c8284f7))) (q (q (ReplayFast.packedGroup 6 0xb4453952a7a13a2d02936c2e905c6295a415c6c90f6e1ed420f8fd9003620aa932c6d11db546fe36484dca2d33c743688f1e86e330741d28629254e4a3c96683710ce201d403b826f14d22ac40f582dd16aa08d45b1835b0e0a2eac3e4916922690dc65be92cd074a1ebc3828bab0f924994326826724da2ac4038837114d22d8c0f8835d0e2a0f4c8df8852a4db1f240f6836507a6214c3ff926ca4cb0e94966870517561f2435c826f00a24b3c558807114d20b740f88b550d9208d45c48b6309720d746d383d310ae1fcc4419264a59f1f241d285eb0f5e07b41b283d310a61ffc420913504960c7493552cd963e1c145d583630fc14b2e3d287af0e994b26009801b00fd4b1e6ed82571b014b1686f8b9aa58707b425a909ca58301440278354a57f07bc2e6518b8022462a7cac4af25092c366f08dc5084a370252cc74d24b10bce0ca80b285b72c3416d82f314b1219e09690889057016c8438f950589209e41582308817209c433840aa56f1edc3da801b1efa4adc91e52bd868a0922586ca5305c22c32956d2bd0da64ab295ecde10daa375295dc1530a954ae624d805d08354ade1c99086a56b0bc458952b389c24ac60ff85daa55f0bd452e52ad8da2374a6bec0131af94aae18e8350a54f18a430d9286a4fb0bd41ae927d00e22a9c55083530252050c5558713254d49f693e8a5aa553495403882df153d0e2613392a50c9a0e22953c3fd201214fc44a886887131ae43d79257252e4a9c1ad86c9247a10b45b28b8b04e221a41a7884910f60be4182849316e206f41c452a78f5e4a5c1ad86c916ca2e2c1a983fd02862e72952c36516fd45a68b483d2a5470bd4552807114b94a861b28b92a53f0b7c1ad8b57046a2d9294ec35d15414a6e92b929980e22aca94bc2df16ad4a561b287e0a5270bc4944cb1525122c4a948d00910db21b42e6528f864e3072946c0732505409e0f69026a50f4a1c6ed528b87260264843528987fa2c62943c6d11bb94a160f6909ca5070bc454b528190b20f4a93fc2f1161d49f61b89270a4f713542ed5279810a116a93bc1d51eaa49d604882c48107071c0ce8083058949ce1fe853ea4e30bd4521526f85be0bc4586526d829a04a4096835316c544d61138235226949ae1a8926982520532933c1f521394996061926381ba11c42485261878202ea92fc2f514c149768198fb79f6e3cca84ec7cf213a3cca92dc2df169549661788b20a4af0bd4535525585be0bd452c5251834e02e2536c2f514d9307660e9250a03b40742e65253846a0dc2928c6290c36376a6e5c7150e7536f66e58dbd08da36da6e5c46908fa372a927c4372343014c8d0524d85e22c8a925c4bd1711492617a82f114a5491e0b6839ea48b1f1438a92438dae1cec46d88cea47b032c16252179162234436b4c1d8bda193460e923d0da2490c15682990c5248446cd8d890122098414682bf04de485a921c6d10c9a18a49218d9b248e09bc02885eb0f561c2c9228bad2426092c1db82bf22022b8a923c6290f4a490c6cd87ab0f6a2c7c12b8d7711ee49162f6870b24260c148de52438c5219341308b1f04de1c145d5835d06ca2ac45b18071046a4906534923f85ba2d5291ecc1d0c5236d41e68da6a4530bac1688bc09af70bac5a14cfb96460eac5884c1d8bda30746bd9229055a0a6467d92111b12024414686c91eca36b491b923b88c636ba67dc223183933e667d846919f148a636885ed0446189c914870b243548e623a847b199148ce6dc8481199d48a66d4848108d211d46638dad245236ba913c46b1a01488e04880b69af735ec60e4ad985be2b6290cc0e5246e35f600d807a9af7088c6ee4c1d8c523074368921704ae35ec15682991af236646c44d7b8bda17ac6d886271afa11d4231847b1af636dc9138cc89afb189c2f6870b2432484c6bd8d7f08d248cc6be52178bda2c7c90882ad0532189c6d48d8908d211d48218dad246636ba60ec6290bda36d460e92230daa485c90882951b2a0244313828d1b821b2422f8f651b9930766da82571b0a36646ca82951839488e3148dd51b6a488c90882951b2a024491b52238e16488a91bc0e5246b00e405b52338f56125c1d0845aa44718a46da87ab1646488c1d58b1124630c641cf522f83f206a2916cb1f24571aa45a25229892e3d42913d06f0d923d42912c12f2111488e59183ab162205b490a522180a6106a90fc7e90605485e6da8b1f04ae361460ed2170dfa307290ec3b51689486e3d59213175a0c641cf83b702da2b8a90cd213063246f2908d211055a0aac66a5211998e0abc6da4fa589363e926ccc5ed0bd6484260ec5ed0bd601448378c1d057e46f46cc8d9507062dbc32c8b70a42f17b42f58051183a46f41789212a42b2c8c1db8ad2a4272eb41d58b6ea4230afc123801b051946f63d5839d073e0afc04c828c9c43082c42e4c8d991a0ab414a8e3e991b3ab414c8e20953b3f6454e43dd87ba32322f0c6dd0bc142960f790a49fbb15c47ee51ad84ae46f2656c02f19593ef63de91ac9a4315d47de479789721e5a60dc60f1835334e6698d20a28b07a48a250e18f824382903c1eb215123de8b788f6926707a44994c6f8aee31ba649c02f192542860198faa8cbf183c32f5083818a4282826c1672105172625b904c876316cc2e442a38f8e23b211dc2a3240d) (ReplayFast.packedGroup 6 0x17ac3db87b503f202bc05881950782077c11f818c890b0394204c20122b50b661e98ae310ae22cc16c85850e122e4216dc7ab0f4a1e4c37e856f22b22eaa161c5eb058506d616b8b550d922e243e781f5175a17c40da8ae3076e162c1e9885711660b6625784f6836b0b5c5aa86c91712032c3e781f5175a1ed40fc80af016208fc5b184af0b0e13dc45788b7108221648a38f331736484c35b910282c31c2c4538083163e0b6c0b0820124de1b2458a80cb0be217bc2f685eb0f6e1eac3da8b23036a2b4c90a82d9078a3d4435287bf163605e42b6856b03be44742ca8b170a22211c0a081432506092493f810b247a0d6c7da8d5085b3443c58f41b5964608043d2926f0d922c5406585f10bd61edc3da80af016208fc93f86a509620b640da8195034e077c2ec92f324ee1adc26d928310564a4c1ad8e7085b3080493780cb0be217ac1e68cfb1d02440c26d86b7082e4a4c73841b581ca3ab20b0c70b02c10636979908682c349bc3648b15163a12ec0fa87cd12c20284102860b0f561ae4591818d15a648542c5909505b222ac456803310f6201410d8c6f228a205458d81bd02ba057c0b091fd09221f6422184090ada15ac83c8b18831b49bc3648b15097607d406587cd014217c42f785ed0f6e1eac3da81f9015e02c47a886a50b0e13dc4568879090a111458d816f0ada077c2b580fd0a521adc288418b831606d40c64b0d8066086a16dc32705b50b0e06581f9015e06541de82c3210d0b6e16d8b1d114e2c7c385924d0f9a0d5c5868ad3242a079c1e9885511a21c1492c8c1d199208043d284ab0bb533263e686b90d4a1b5a60ec6d10daa195c75684db25692c3645382010f4a2c7c385924d24de032c2f887b5015e02c4352823f0e0a49641bf8f551f62440c95a867d19f6195c75c423f8f6e1ed47ab910303be421c0b4823f00590b6e58f870b24de1b2458a835709760b6c47dcad3249a48547db909485b72c7c93786c9114e032c2f885ed0f6e1ed40fc80af01623d4416d8f55229a077a16dd26f0d922c541ab85f10bda1edc3d587b50f4a4a0c382837f1f2a3d5c881904321aa33ea0c3c1bb030d0b0e3d587b50f4a1ebc95e82c285b3162c84a8fcb03190b3e16782db163e29a416c8b54914f49b49248b1f05de29a2069c41b01a60b121b8d2e100ba1b248f642d59afa1394364828c81070b541b8808304463d2a336d2eb25c5020e30d808301ca0b54038806100ea0dc494782230bda17ac13792ad25a24b7c13786c9046a0afc20d8d930cda36342138bc906b62b0a041cc1d06e24a3c16a8223007217c43db87b5259a229c338826719960b94041927725d1229e96692dd04dd19b66d3861f8532361a187c1711e9d0b9e01c92d485ab4a3c1b8830f0c362ca436482b924da182c31492d319a64bf46cc826105aa18d430f8fa505ce012c8f488211186189c6698b0d1992198a30fc0cb255a03a40fe88a725e10c3e9478371183a17c42f687b70f6a00e49368b2911f6039406f80e30c3a187c6ce8d9f247a0b9495b90430122077c1878f5500fe19b44694d9f8c3e187459486c924da17b46cc805125a2362c1758d9f00e64b948d092ee9b3f01fc97b866d1af536766d38da108ea367247dcc1d06e24a3c98080390be217b43db87b524da2ca407280df01c64ab447d8d9f247a0b94821809103be0c3c7aa92f11b07098412a8d829b3f4ab493685ed1b324b446c986271b1610a4972807325ee1c146bd48fb857200e42f8860b0bd61edc3da8da71b4a0a646c38d99012223ec1728d77005a077c12b863502661adc03f882b0842367c331804b118620848f45301a4da038c06f80e5165218ac01c85f10bd61edc3da9301247a0b9495b809103be3d5435b807f10561102980d26d01ca2ca436487af0f4a0c6c31580390f561ed447b805111e23e1403f903d08814bfe3e49026a5fb44c46d352fb9d020a6470b52cd85d64b327a2cf451d021b4473f52f9966a12bc5a052f785c64bd61b28a9aa5e7016412452f195360d6c59552ef8846363296bd04301220ef405d4d7b85c635ea969d2d325ad4bb656583fd158d4bae26092cea5cf012c8f45261874a2b0c0f6814d0ffe214c7f2926117d1362e6c58dc09b1b363414c8dc4a5b3403c2714a7f85d629fa179c08f05e548ae04980b6a1cb4b9c1624d8585d22a3266ac03f00f5332e6be803905e635f43db87b50072172c8724cc999a64b643688f651b8233542358dcc961b0b9c6698425161a0abc6644cc195362d149158b41167e07bc69042e799960abc6e242d59b0a0abc66042cf859e0bb416a82e714a949b6175926ca5d3077c973c0cf016d333e6ea82af199d362e14c8d8aa5c70bac9714b2985d62ca2972c2eb05c62cc2971c2d1176d377e0bc83a29b7b36f46e68dc108ce377a6c9cd931bc12ca617182d116514b8602e8246a31b463459852bd80b24af296fd1bb25b54b7615f92db9bba0a646c852d999a61b4496bcd95052e33526c9c2991b254b5605b9275819e49d2969c2af0532330a968cdd51b1e0abc15f91bb199d4a2e1748a83095e2a2a6c7cdd50532363a873c2e9095a2a0a539c4451a3d295e097812d179d0b960e7928b05890b3e1728a57059e29ca172c2d305ca2ca2187c30f03aa439a187c7b70f6a1ebc0ef830f06a929fe1748a7ea59f0b445df52cd85d2)) (q (ReplayFast.packedGroup 6 0x1934337826724ae1f1436b88cf10d610b443488b190423282434d2550d920b64957833905721c5c2708e068db7189c36d4855a33a20523f7c01d00f51b6e2f592550d92488416c92af09c21b6a38bc40107fe08c236dc8691e46109477c42098476082413e92791a4518c636d88b8890b13846958e3d070f324c7f0823a86730bd452f42d985b22dd425f8a5c85ab020c3d282d5054a0aa414992cd0d920ce401c80b9016e02447139251033a4b6471f85d925150ce617582d581460b5405080830f4a1ae442a8a6905ba07c45aa86c91712030c458848514d22d543648b89018616e40f880771562269401c86710142093430586b9016e12cc048927501ba089c13282350fde1fb45b1884110f604b41ad833f09221f8c19c8e7f1c2e18c438b8685070e312a458ca6905ba2d543648b89018607c405087a50d7222c4242c4ab01ba1fb443d84910172121427148b194d20b745aa8077156200e405b84b324ea099411a8e8110e30d6c5b14855a4aa1b2442a88710172138c82c86a514d921c692a8077007219c405b927504ca20ac7a24855a4aa01dc01c885525aa495413282bf1056387242ad255007209c442a90e490d33b6c36a8eec90ab01dc13287e11057495411a815f24e20d7c38292568fe30e9490d4485888a403c2cc8b9e85ab121496686c909c217c404180a3090a21a410a92cd054a0aa414982d510aa01944be86c914fe439c3f842d58d921ed43d2826505aa12ac54092b1105521a617584848fe300e43db87b51d5a38fc04882c10b9621c216ac6c90be217b43db87b504ca0b54032815902a625f40ef84e1058238fa16ac7b5199620ac75682d51c4d121605080a30106085435c87af090a29a45be82dd03e22d543648b89018612e406e87ed10f6124c1fd83fd17361fc485588548fe31b245c48b7d14d2030c25c86b903e2028406e87ed10f6124c1fe8b9b07f61ebc95d82650d922e245be8a69018612e40f880a101ba1fc445887b5105645245d244858146020c10a87af24aa4abc364848510aa01948f6925309c221a24bec039011e408487b4869a4aa1b2416c82b9049a0854305815f10d209bc30e866f24ae0d744b0ce6111f600dc5d848fb9bca39ac43cc637234921a60af82671e8a1c141ae925690ab00e403d82370c3609ba242d2550d921384242482b807201ec6be804d009e43dc84381fb2205121613692af24aa1b2416c848506fa134692b84878cae3c72242c26524aa00e43d58ccb00f635f402690f7210e05b491843c1838a176a16dc3a5073d0b6626884b714bd057e17a8a5a8147028c04182151e96028c453808302be2c7c16b825b04ba093c5aa86c901962e2416c848701d201cc0f081f904022ac45718ba50b121f3c25784f7116e21647f183a5076e0b6c5d642d9971217c45be84ad07822e9410080e91f4a121455882d917360ff44158869085920ae3db86b9107e21ec8a3848f16c6111409b88e5173d12160f68fa50f4a175c2b7882b0b4216542cf8ae3173e2eb422283b70ea612147f2482b8f561ed43d28b9122160fa475f8df707fa4b1447b415f85e2057a243c43f087606367978d3509023b920afc8a724de032c36480a30d722c543e684b1031a2c7410080e91f4a136c95a815f06ae121c94182d9251221543d287af0c9a195c52c415f914e028c0c68b1d24de032c10080e909b64ad47d286c9162a12c43e686b902be4a0c16c92891056215621684b110d221ac43d88cf091e1b5c23884691a2e1874681482b8da2195c738837b24b1057e95a926f0d922c542f686b9105621e40af81ed09621f3442a487983da4ad493786c9162a12c43e686b910f20e9442ac3d3204e214c42b8855037e21ac44188d1085e124423486d690f349bc3648b150f561e9486184571636111478a86a5249a168c3c9482b8da2195c92c8703162e442c384c3e91dcd063693780cb0d92170c0c6870903fa03a403984dc8e132a5c243c3650e0a49620c6c487251a49bc3648b1509621f3406587af031a03a47d29089025204bc2a58b18831b07d493786c9162a12c43e681c503f22b4c2c484f7115621240c644878b8649bc3648b1501964ad426e80e903fa07e454b815f2585121645488a310a10f063e781f517122df425a83c11562017c8f682d925222e6a1e0c4b50f9e07d42f687af21124b0c094812d074a2d8c16d9213060a46f41aa42d98f5e42aa0c6cad3031a1c2c47d418d8f5e0d5c1ad927f06a21c2c17c830516460e2c5884161965249bc58f415f8e164852051c8a7090a0584171808302c22ca40c682d905d61b2415482a5014208142f6860b0f561ae459a897d16822b5c0fa87cf1ea2162425784f7115a201443c8c6f0146317c0c58189090e2cfc5978033214206f40ae815f0ad6205440e91fd077e1f6443085b10802307a16cc29305520a9471382c3812208fe01c80ba831b229c0b08b2901961b24041829305520a942f885ed0bd61edc3d587b503f202bc058823f1ea20b64161818d032a069c0d081df0ad63d6497982eb0782096c1278dea87832cd45a084af19810b6605881f9019617c42f785ed0f561ed47139043220605b41cf80fb009e34a20dac4d90d95058645384850106058412e825b114e0bc45d282d703ea1f3c5aa86c9171206d416d83a5031a0b620dac24f04b606d20c6c0cb0be2) (ReplayFast.packedGroup 6 0x1f2c90b85cc825717cc00380a300ea04aa318c58d0ee904ae382812a8c171f3c844412b825617cc051800700e22ac43058bab0f920d5c3188b63025a409c38587f08c6317cc051836b0c1704ac3828bab0be6001c09580a300e24a54558438981fe077a095c5f3000e028c1c4812b0f9a0de40388aa506ae2dfc1b58b5b0e2a04b40f68666825717cc051838909860de4095433b9dd62142095c5f3000e020c05183890f9a0b7c038812b25361c5c038860b0d7216e432b892706ae0934102836b04322a8440a871510421cec47088d711be213441f88bd11a210b436b887907fe1a0c318833a825717cc003808301460e24458820105be09941368357049a182c434836b04322054410923d01961f340348061049a17cc2f887ab02562d940969027074a1c2c5d783b707562b945b8828102da44f47a7412b83da1f342f985f10f6e1ed432b8f7102561c2c4be814d025204b40ef8b6701320edc5af8fcf15b525f640088e10e7904ae3db87b525fe04a4096812b03be08b41728dee919f0ff478048698be6001c04180a3071222c410085ed0bd61e9443448b186f2233c36488b1096e13345c348b180e21f3416f835711624a6c557865703ea407438a836b154122c63e6826504da0d5c0f688b1174e195c1b58b6112c31c540968f6e91f73db40a648b18f9a0d5c126860b214a22c4019812d0256086c40a8821045a383432b836b16c9233e16f92a9252e2d4c266913706d62d1a458c7cb099a42221c4c7050fc217cc0518083042a0e24137800700e20b62434c6cb10b713642ed42d985b24aa494d823525390e262f98007014601c412680830c1617ac30e826707122a9495282df16961b2491e922116ea216c258896090b70394415cf650fd91fce25d9136871317cc051800700e20e243f047ed9e7e33dc675846919d90e2616f8389096e1c5c1b28b570d922e2a38bd2a90d922a9a1c4c3cd0e2e0e2494d471784ce19343d7836525521b2493e46a1860a0d421ebc365153d0b661b2929e85ab0b7c5a9418d89762dd4364925a81bb05e40b88512800f028c041821505aa0b6433880dd1e9a001c1eb826e800f0aa4153824d031a08543388cd30d4234b4210860b04ca337431a86631186208400382b92599001e31a8421000e412a350c4210c163e9421d8d190d421b6e7d78c8887af0afc96640dd81460b6404182d5031a29a406e82dd07ad199e0a684b99eda1cda1ebcb550d920e1e2598b8881bb12e403b8ab103d619c410a85ed0bd61e9435c87af0d962e2415c80c30cce0e1c7d2843b01ba09bc3a68bab226a210c3f9888324c5037606186710842093430586b904ca0f5c36d80dd1926205c3ee8c890cc618d42408df08db71fb443d84931912323c46343878bda17ac36582b9171201dc55881eb0ce2093430586db04ca0afc11a8b630e2e33bc1c38e168e2f0d7c3828baa8db7108430586b907ae1b6c6498815102e20a43ee823b2416198c31a8f651bc51b6e06180dd19ae1fb431a887b0cc6124c461882110f1199e03b8ab10ce21084126860b0cce3e9421d86a10436205c3ee91fa8d4300dc0178d108ccf09346968f231f1e205c3ee86630cce0d9431a8e8104ca381a25cc6c9247d0b6604180a305aa0b6436492cd0d92063492042d981060b5410a8f4b09c20b62242c14306a50b6604180a305aa063416c866f175629a45be8b89097217b42f586cb0572093430587af04da099c91086a1090a324c40a882111f60d941ae8ab124a62d8a242c24d1a26121466b46a19c0e3be4242c8b110f10b66270808301460b5436d818d14d22df45c484b90bda17ac36582b9049a085430587af2442121413783571a4e324c40a882910420b6435081530a962e6c1fe8ef48d4329a45be84b9241a1ae455886a125ce380a350c4b9018637f43508492890b17ac9108b7d0bda1b2c15c824d0c160afc11a826516c61c5c6498815102e20a441087dd04760b6470b84851c5d1c5e6898d2b084a189c68346db831a29a45be8b890972138478f46a1845e21fc3ff9206890b0d74319866087af182c1eb8c93102a20a4410823b090a3e9421d84811bf221e476144859c0a38f443c8f651dee3c24218885a87af182c6958cdb1f4a10ec68b886907ae21e216cc5ed0bd61b2c91082b91dee08ec71e82bf10f23812118c7c511d90636894818c841300dc7d5418da4aa1b2419c82310ce2063421d84b122d1063633892550d920ae4126860b041200bc10d881510520634368823b08e212047678f651c55063692a86c9067212c40c68fa51e3d063612692550ce20824305802f05720b6410d881510423c040c692e71c1d0b6603b826510563a22104c67124aa1b2415c824d0bda182c69b86d110d2343c40a88290d4211a41048d231eca338a118d2550d920ce415c824d0c1617ac95782d924421b6c242861d04ce08c464988151042233c38b84e11dae37d2467d2550d920b6427084811d7508c692a86c905b24abc19c82b9119e10041ff897d116208c24bec4e119ad233e92a86c905b2138468944858db61b442f592550d92488416c92af06720ae4126860b090a233c64988151042138470287171ded233e36892550d920b6446744858da2495436482d90572093415f8484919f138469548698436324c01b8d0e8db7495436482d9255e093430586b90db6)))) (q (q (q (ReplayFast.packedGroup 6 0x26443044993933a267c30443119326265430442db8d8e1b2400388a71e0a0b6c21083111d76269c5c48ff11f4a105c5cd83fd1eb22eac37983f117220fa475f4f5985b61b2475d8b8908420c440038fa517360ff436384170cf23d6275dc2f10d8e0b6c21086c906223e9420b80070cf24a2475d4fa58d8e1b243d78f6fa44242aa781c03d017938fe18483508623001c16d88a71e0a38fc4d38ff10dea2ac458f836103da1b245c48bab1e7e1f2466d8b9b062225845b1431188423c144d383111fe13bde01c807e9c7f0bc40038ef70dea38fa75dc6c3000e3bfc36886b11e0138fe3e680071dee4a0c36382db084219e436492591e7e0d9471f8ebb09fe3a1c7bf837e9c7f4a0c92c836505b63cfc36480070d8e108433c8b171e060dfc71f84171edd3c0e21083f107d2399a71fc2db000e3bdc453842106231ebc0a1854b0d861b1c36487af06e2106c91e835500360c4414742db914e0b6c71f807316f938fe45382db00e64ad216dc8a70f4a0b6c71f903116f938fe45382db0f4a40c495a42db85b638fc00388a71e0a269c37d8ff09c7f0b6c00392831c7e0bc43648b1d162a3bdc3e684bb0de607b45908a55115e236c7d24e3f85e24a0c16d86c9000e2c7458a8ef7097638fc58c8f030dea2c82781c3651e050b6e4538f05000e0b6c7d78fb1934e368637a8ff09a2f07bc085904720350b6e7d78ab117222eac5d2836503de0b6c5b18da1115e160481942db95622eac1b28007114e3c144d38ff1174a2e4436380cb0d921eac3d78d1705b63ec4184903d083e016c1aa4fb18d861edc3da87af0286077c0ae8f7f09d21bbc2838355173e480c2b888ab24ba22841d28557237a1d5c5b742db838607e4571902f0b0a2dbc92e831105b5345e5588bab06ca001c4538f05134e3fc43648fb11a2d3e8e7d18e869f631b8c5b54faf85e2001c77b86f5163e2c743648b1509762c5c54b81ed11be22ac450887b115e236c3e680071dee1b0c35c87af24b20d9471783a51f4a448c58c90df1efe050c1fd84e90dde141c2498355163606f48de85710aae1d5c5884fa7857e0d527d2ca9706ca2c3c38a87369edf108459092891eb33cfc77f4f518a8a265a75dcb191d763d36389889511ae1cea79fc6570cba2c7a5bccb810f7e2de2782c211041e48f265fccbf258d3c0e0979108997f09741278e0c8f2b13fc7f6473d9ae6455465f47398e7a1e5439c4ef9920e24143044ef792be258c7f84eeb89fe151276dc0070d6138fe27f8f7e9b1f38fc6c74ed787561d543b84c6f81b2077a332c8e107fa04c4332480583d2171c45680ab100a31ba766c4831a1530762a58c1d0a893b0e78e8ed5084a3bd275dcb1516422dc458c4e3f855238fa713ce2725b539c61548dce86771ef41da81ed067638ca71fce3f05263752735c3b524cd38ce1da83651fc938be1b292849c4f0a4c1548e449c0f39fc73584251cc1374e1db8ae09aff35fc6e9824f1c0935fe12e82571afd18c63de8630831702ac1dc810b031537f61d2928098cf3d349694c3183de3ef43cc90e0901330c439b418b8d52164c0c588090ee929563e385cc94a7319c52982d114a9319e17782e918cd37c61828f849bdf432c8da4de5826214f26f1d275210d372e5b18d9d226e2eaa6d0c12d0ffe05326cfc577163536662698d989b3b492c5344d998976297a6c9cba7173a1f2c9124d8d8cae4912205c40b10f1354609687c5226e449436a880111c2372a694ca9b1a330b8c5584d1797122e945cd87cf025e12bc8444d1385d22922683c1c30ad1340e2bc84451d9933ee10085d70b3e1aca676c36506b62f4a5e3c2a505563342493c365028e4a143059137074e04a44938bc703f2440a671c3fd16e2336c44d81b91102124a66ec1f923cd336e0978b7119af3e9c0a64cd3975a2b8c665c58b076e4972003c621000d33263d2903099831114782468383de1a0a650c35d1b95324e9669254991f0fa42228eca98973c4c2358d34983f1f149214c1d827a144a5d8c23506d609ba5a9c18d16a62dec36484b7170d0636266818c85b30d5c16c826e96e304bc29f4aeb860a46a2565c2e914ed2a7e3e790551e6521163e388448a7f0ff4389853e924f2aec5e88aeb07664a12422c1ef1089237e3e585cc9163165c2b542318cae08c20b0d2cd24aa4902095c161165249bc16b8b548147496c5be4083953e0b7c5584007800e17cc04191290255001e30d85eb0be6001c051807511be1b2491080cb00d201c4458808302560a4c15482150be217b43db87b501ca038c5b882bf0122410c1378f4f02e20d5c0ef86b715960bac4934acb85520bac5638acb07fa3c0c77c84290c4e3b125b8ce471c6638fc36a84271585296617582d1156d25f625a9266916317cc051800700ea22c2493c0690be617c42f687b70f561ed4071809120863d3c0b881df025203ec930839e9163237c2f980830146001c09582a9054e22c469b8265247a01a406585f30be217b43db87ab0f6a038c04890431e9e05c40ef80fb073e17b496b48b18be6001c458808302560a4c1548215014617ac46f86c92442186c13782bf046a3d3470e8e471c66039471f842706b62f2246fc5f3010604ac1538293055234dc2f691bb1c8923460798144872f0e5c0ef48b185d604aa434c4d9205121360728d368e2f1c541af873a8d07) (ReplayFast.packedGroup 6 0x124c1fd818d1562494c8558b6317360d745a9418d8d9236745348bab03e61f1c2e688af11b61ebc0c68b9b22460d7c5cc8b62831b13446e5415f800e06340af83110cca1b248a787a50402175c2cf85950d863c1422b8cfb1b4200641ef8027135a02ec16c49979d4e489c74c431182be0b6c36186c7000e199418890088f7f006401380ba86230b6c0c6866500ea080478280cb02be1b0c36386c9000e1e942eb83f10f7e41642cb845714c6105c5b389970dea0c424cbcb8f170a323c5cb47bf80ea0fc436186b11e0a1b1c3648a63082e2d9c37a8609132e1efc4d64b67931a3682531c0751e0a1b1c36487af203a3fc44c7c6e302810c460a386c30d8e1b244c783110c120ff400c89410d4e042c1f48d5693570d6c5b347bf931e0c441fe83e90d4a3b12353c7b70f6a03cc093466582be1b0c36380070dea3be2281c3f121890f766b986d11ae1057e363800705b606340af80750cea080478286c30d921e9433286b10a060f7432b8a6287bb1b0c35886c90f4a263447383dd1fe1140e36186b10d8e1b243d28b8b1356267c8b086a71f662ebc57283b70f7e164c2818ba096f308d45bacfe1069d298e2eb8f2f0b3e1654352845717462e342228f1287bb3ecc5c086a515ba0edc2c983dd0a0716542818eb702f20f12332c2db02be01d43328b7f1726001c36386c30cea1ac41f8889d87d2298c3bac6d11dcd1996363800705b6057c03a86750eea0fc4951865714c61f1403a86c90f5e2aa45c192531f4a2d745c787150cca364a3bac6c7000e0b6c0c6815f00ea19d436186c90f561e9435c87af0d620fc43ba889d0cae298c26186570f8a01d45c181ed06ca240c5c78a5f16ba36346c986a511c62e5442c85a307a60e943c9489d80ea3c14952898d1fe2227482c8b80913b1b245ba85b90f8a1eac35c87af17322d6c38a812d0e6e235c41f916b24022da417c816d077a0e7a3bac00705b6057c03a83f10d861b1c33a86c90d721ebc3ba8657113a298e1f48ee4913b130c32b87c506222e0c1b28903171e297c5ae8d8d0d4a1be45ca4775800e0b6c0af80751e0a4a944c68ff116ee2b740f687750df22e023bac58f0f8a1a941db87750c9f423c1e943dd96ea2de456e43398c9e2ad20afc2db0d8e1b2400387af113a108433a833924ae195c1ee927124a6057c1bb8f6f082e0bd4531835d07fa39ba60fc13124e529960b691a892073d345b8489da55e0b6c1ee807724e11a8e7448f931cc5193e3df8aac87bb0bd492b8a6514c60d9436483390b720bd448180070d8e1b0c77c87cd05b61ae43d78b9902be12c462187130d4604bc3528737183e238446b864f113a20fc45e916b228648043a883dc94cb495c00386c70d863be453286fb24bd29963d782db000e1b1c3618ef9031a13440af86c906720bd43d286b11ea2293482c900f14da1664352845714ca111478a4f518e2a04b41b287cd021612e48f24c438df229b25ccc36b1ea12d4e46d912289a308d40a18f7f0dde0d5216cc6a52235063616d8007031a0b6462184d10d8e1b0c37a899289a313440388aae89a32e9c32b86c708421f3436486c30f5e07b41b284d114be3dc45cc44d186ca07b43e68b61025a23ec6c942d989a20b6c36186c7000e0b645a9900980e2432a7a8c23521412d4e3d780070d921b1c361818d057210845a984d11e0a0b640f788df115e226416d90090dea263c304907707ca0f847a8500981961ebc8048f051b4140260138989046a0dcc8438305069d0b6626887cb057206342108b5305b61b0c36386c9000e1ebc0fa88df115e21ac46d82d92012364c94d5009a14a10849298a5f154e2acc555865720110b6615c818d08422d4c3e582d90582219c84a4d938cae328216cc0070d921b1c361818d057210845a981470cea0b6c3d7823514be48848618b8b173a364c1fe8357079a0b6474e831b069d430e0fa88df115e236c32b83650e7142560fa88df115e236c1608b650cae1ce252fc235028648841aa8faf16d5134600386c70d863be4364818d08420ae45a982db0f5e0bd40fa88df115e2264268909514be430c8239270a1871b240c682b908422d4c3d786c705b6139400386c31df2134484a815f06b60de473e5095846a0dcc85044d18d92063400386c70842139415c8b530cea13420c6c18d16f6430c62146a38ca61a8c60f50798082049a7dbc2351f6d063616d8007031a41e484a80710d861b1c865c6f513514256957927106fa3d6283cc18d212a432c16d82b920f1432e84a90cb03ea237c45787cb05b64a6446d90d58e2a0d7439b50cb8f5e0b6c8658aa524a62d6a865d095218701d416d50a580e22a82850c309069d425616d86c90f5e495c19c927124a6057c38a84bb0f9607d41ae91ab11bd41e603a8b52a08f1b8c7f64ef985ea3be27e5c4ff028315242a281410835063616d818d000e411c7e5505586b62d6a823cf050d861b1c3f9898d20431bd4304501d87ca0f842a24fcb85b64abc3f9c3791eb10b061b2917a831b0b043f98b5b031a44dc5bf47f38d920b6c160807524ae0ce43f9815e85830b6c11a80070f5e3f2c868834f04220b047f0c309060a3fc401390869f970dac16d4fb782860d547bf8faf84260f94377860894bf297c52d907714c53d663d287af1d7719cc3a649a9924a24a4304499f935226ac304498f931e)) (q (ReplayFast.packedGroup 6 0x7e43e387b70f561e943d7848f16de07ac2c087931f8a41245cf88ab112e1d5c0b388a11736155c826814309d22e248f3854d0936065c90744b98fe21a8416084b8906312bc84144b98f8e061c571870d09711a861b287af02121f1c0c3812b15c60dac350870d17211a868178d1716de04a435047fd8b1249723f8c187174a0d943f886cb030e04243fe81f9024a20c40dac16d036920c65d68b6f0756161c92e47fd830e334a3f8c1870fe11fce0ba828c8fe307bc3d58bad17220d946658c311f7a2b8c9098715091e2d8a3cac1d501d11b2e0c38a690212061c91f46a7830e2ac225ccb9116c604b468b41878212061c954812a8967042c1f48d5c831b080403486a6830f06340c38701021207c400384b90a7212cc92d83f10aab1a9438444b3821204ac3f98186836b1eac1de910105b606a20c6c707030f063408487a5036a17dc2fe86cb10d2042494b836502124a5c16a8d510cca07bc0958187098e295445788db031a07e43e281b50bee17f436586050c061edc89184b3028642cc8f341878212061c1b29296830f042456c92970f8a04ac0da87af1aa219941b58309030e0d440f881291a2d06d608481b5252e0b043328d5105aa155482c81090f4a4a5c0da82c10cca354416a85551f66001c388455582124a5c0da82c10cca1c540968ad90aaa12e4386810903c61f143ca81f08aab04246a882d5031a1e9435c90310aaa496a3cac10b1011199616f8b468aab1a942618d8c8a731a2c35744ff85be2d32247c16d077a0c141cf41b5821204ac0da836b091e042494b800703d61a941b28e88830f04240c3848f8e1a12e21c5c20f04260d3a0c3c10902560dac0f187c50f5e162c82488af11561ffc424818724d50b6e34a91ba830f0be4182838b091d052e0c3814a836b042400387ab0f4a06d494b84b305b61c441e184ff05aa168c0f5879289ff1f140f784c70b9a22bc46d836522450b6e08481f1252e06d416d84b289a3228c3cf42db82122b641b2810b03c6042409787130f8a04ac0c6814b1002238416d873a89670b7c5a842f78c7219da0dac18d0212001c3db87ab0f6a1e943d782f702560b541b584851f0a400c2598711063a168c8329007036912e616f8b5889670424095836b1f0a07c494b8ad902160c841b28d4c891f0b7c5a4440b90ae201c815433f8c7219d217bc10902564a5c1b28109031a131c0f787cb0b9a22bc46d873905b7195c03a925a83e30b7c5a741eb8d161ac20c6c1091925057e36291a68213001c15c82db049a057c4d189a71fe2063406d82f71066042437989a3134e3fc436c86c917121b1c35c87af175601d45be9161175a1ef47e58b9b03e20ff425689a513420d945b889031136195432888811176111c247410982be001c4d189a71fe21bd40af82db049a0ae40c680db05ee20c43f4800703d607c45d58b9117361b245c487a50d7204245d28365040201d45be85db0956338a084c6c9171216e44d189a71fe21ae40f787c7067e2d8c1af8108867f268c4d382738a063fc20f5c18d02be0b6c0f581f180e22ac20f5c15f17560b6c0c680070d861b1c36487af00ea297c5b181f103da07aa0f8c7c9175507ae0af82db031a0d945c8824d0572036c17b88310fd21b245c485b9000e268c4d38ff10d72042608486f917590426096871511f6238446b8801107e22f40a59201021246ca0c6c6c902be2e242dc80071346269c7f882db0f4a1ebc53480c3031a07ac558925316c607c43ca8b9b02621bcc5d5835d067e2e940ff85d711ce3ecc2ca8bad15c62e7c1db8fe502ca09ca19fca6903e236743e7835d0b9a2d4c45741eb9346269c7f881eb0de62eaa0f5c33f174a29a40f586c91712030c2dc89a3134e3fc43d286b906ca102c5cd812f0e263ecc57180b922c212cc0538bad0f7a164c6998b530b2a21fc40588bf173e1554248440b8d922e242dc87a50d721ebc26884ff0a922d8c2a281c50e2a0fec2eb85db106a16542558bad173e124c3de875321150cfe4d189a71fe21bcc3648d9d14d207ac4d189a71fe21ebc5d587c714aa22bc19f8b9b17322d8c1af8b52867f1b245c48d9d14d2030c35c81eb17562954455887b09260fec4d189a71fe21ebc775418d82be29a45c8818d02be0cfc00389a31f610cfe364815f1712030c2dc80071346269c7f882db0f561e943d78bab067e2ac492981ff16c6176c1ae81f10f9212ac8238b9b02622d4c3f8885310160f4c0ae83a524260c341cf433f82be2eac3648b89018607ac1b2833f173604bc332433f82be0d940f586c91712030c00389a3134e3fc416d824d0d8e0ae435c87af0a7213445b1840b09660cfa205c4d116c604b40f58b89018616e421084b9240e05045d687fd0a0e41643f18b9f02ca2b8a19fc12d0e2a102c47d8bad20b22b8c085814b0ffa20fc43d833e91f71ef439b440b91c2235c441883f067f124c205833e8ccb19945d687c909661fc638985b90f561ae45a9887f101622fc248815d0aaa110c4588b9e8ccb04bc0f587bd11f6448a281c7af173112e63de8b9916c60d7c38a84b9240d06360af8ba51722001c16d818d14d207cc3648d9d1346269c7f8866516fa139428146659eb20d5c37887f121390c462e382d9a08a05220c6ca69174a07cc3648d9d1712030c4d189a71fe21ae43d78bab0f8e173445788ab10f6) (ReplayFast.packedGroup 6 0x2f9c7f883e9031a168c3718f5317e2301422b8d02831b2f9c5fc80cb16120634259465190fe001c2818187090e07ac78281090f920d9437c865089cb07ac10087a509ca01a413485db24323d2a0a5c3650f92052a328c7ab0f4a3fc450a814b0c9e256a0a5c3b30216163c0a5458d8a063324243c503030e21fc13980071e0a28d42434503830e042400388090de6121e37c8ff0867b042c243418790fe1b1c3648109000e1ebc29c867f1e0a061c41a8d7b17e2302c7f8807517ce0cf47e58bff082e1aa4467433d80ea2f9c3508bf8830f001c084887f0a0619fc0f68f050d8e1b243d287af06ca40c42c68651067a061c5f98be91fe23f2c66d8c00867b0d940f686c70d921ebc1da8fe510a6226432a8ff11f960d941da81ed1fca214c3e486c90d721ebc365833d025e409a19ec6d906ca0ed40f68fe510a6236c42087ff109e1f2450f8bed144616e45cc8bcf14ae1c5419e46cb96a62f8a32ac9f3140e2dc480e8a248ca30d940f682e30d8e1b243d7842b168a2cd490e92e51fe23f947e58853167a22645b8458d800e1e94084887f0a0619fc29c82e320623c143d786cb07e216340c38bfb17d23fc41f4865117322f52328c3650f9204b477382ad204d16361b287c903da0ed47f2885310a2236c465865111f61e642c687708ca30d941da81ed1fca214c46d884111321ffc42787c91e0a1b0c36386c90d721ebc5f08a1514262fac5088b711fe216e45fa86d91f6e2f3438a812d067b328419e88bd22d6479432886550ea11b2e1b281ed168a2ce490e8fe510a2232c91686308d430fc435487088cff140c003853910fe04243d28d8506ca0ba454781ed1c6621444658857100e214c46d83b50cfe2a147d980b914a2164c05581890d52059469d8595151119fe3e486a111f629443cc81fb1f221dc2281c87f04e61b0c3638109000e1ebc6038c090f7a0ed4171836503da2d041e9885311b61ef447d91230e2a2ff47db8bd0890f078c1af84b8867f001c0f542f780ea1372139c109067e09cc1758ace84e70cfc00382f70d9204243e3887f15862b1c25a82e303ea2a6c2e688af11b609cc86a8aba84e724e449d8272867f001c17b86c70d9204243d781ef067e19fc43f8a3b147a2f9c5f88ff11af61f3c2e688af1132140c5e99077131e2ffa19fc2f702120cfc43f84870d9613043648833895e2f6a365c0cb0f6a170c4934487890e0cfc003883e890f21fc19f80cb05ee170c36481090f6a1b2c24389268d97170c171918c890f001c19f8f05021210ac7f882f710fe121c06587af06121b2c96081f900fe00e407446cb85c6268471744e59e0a032c3d78b78890f0bdc2e191be867f07bc00382f7067e170c36481090f5e2a042728a55115e1ffc9368a7f1066121c5cc8acb06be481c44d42f78212216c43f82f705c601d454d42f790b6042446b81ef10fe216c36585c30d92042400387ab0f6a1e9403a806b05ee4bdc05e8a63168e0dfc47b8903117635fc9534b47800e0424531807500d602f43e386c90f5e0c240f589032112363c0948fa694c701d40358a5f817a03940f58f4a934b3d2466f49a187662b5a481c2e3095e2cd246cd1311e59235e03a8d7a90270ef440948bf861a46a2409c30d248d1d460768751102522ee0848007055a0a940f58da690b7042443f8d8510fe0424689885b10fe170c364810915964a2c89b489b9cd61be4547487f85d6042242dc7af114e2e64365c6cb00ea20ca41fcf0501961ebc11a836b16e920d61758a3c9067042400388091fe21bcc084480985d60ba448d46f385d60ba448e46cb8212001c4538f051fe210ae17582e312fd102e48082ed12fd06d6108820f042643ca0c3c2eb147d04260c38109081606d4383842a8c731bcc304442b830e2ac408481b5000e1b2c095880908562d8c1ad837916fa2e441f883e91cc510ae0c38ab10d962024084812b036a001c3d28639174a080442d8187036a2e44404810902560dcc100883317362df40f68b550d722e24256814987fa04bc83f887f0ffe21ac44c81490856147429d48338f4a1ebc86f84850bb6190495c463986e62ac45be81ed134e268c5aa87a50d721ebc3e7883317361d3431c86a717121b0481046a7896a0ff435385cc90670dcc4d389a30f6e1eac3da87a50f5e050c242900310661b0471f860890671ebc1b9813f23da437a404c10900ea04aa353d0e320fd126e00f841a836b06d40c38109081704ac91f807114d106d635381871756126c3d2840b1f660d9424d840b03f6061c08480070f561e945c881eb036a2eb4327c5a307861e4a0dac1ed0f921eac2c681b516c6123c5b783ab0c9e3b5a0dac1ed0f921c5425c8737020e23640da88cb1dae2dba205c49b08160d940c381090f4a2d5491f8ae303da29a4100870d175a0edc7f288571106175c2ed8595095613645cf908317111fc609787c9076e409a268c5b9209a1d5c268414b83c6052c1e9440b830e04240958ae306ca2e443e481ed02161a845d6858f0fe22d8c1b58809074a0efc1e9840b16dd20260f687c9187a2e6c7c2830506422dbc1d48d488fe307b43e484b88d43042c0f683b70b223f940a5c85310ae1ffc403814a897304b438a88088937061c55881871756061c5d286cb0fe212e40f78187000e0d9438687c71722126c5b187150b0246c224dcb910786))) (q (q (ReplayFast.packedGroup 6 0x1aba01ac035196d2ee60ff8bb78faa176a5dac6170a3a03bc7bc4ba38c7a10dc33c4b8d837a124259dcc23245e16c259bc3e1171916162c28b3b0aea2cda56ac2bf159116162c28ad494c7381c5318e67084639ba44bc571112d2b3630b8acc91631d744584ba18e4a38fa5ccc7251731239e0ff88e690271f5481846438ec6204a242c72b090916e632492e0838316d40e045518b7215421b8c64306e12e5e2729170972b1e341994b8f9cfa118c73a4b8d8c8218225a9cd1b16a611d423d84631a092e165c28b8d08ea11ec6754b8d99de12047304b859d0239a423b8cf696a31b241f18b510c9d2e0e2318e5e96f33b8c699846b1e21176610085d885b307bc16c4b75802a007403f4b71807a3ffa5b6c2e315ed2da65128a2d09d628525b3c69308ad2d4e5a9846508ee3b425a9cd1108be34925a8c0251fe12d3e5998ec2969b3b545a3c47f1a4d007e00b801f00fd2d1675984291d292cf66938f0708d63b52549ceb31bda094c6d842d795260bc416b8bb6966b108c2148e9e9667130c26084ad17dd2cc6311917e959301445644b27839a15a257ac57d0b122fda53cca7915e92bde97c84c716652bd657a84b115ed09163218244964b2c841ae8b0e96132a5c1b28b2095f711ec2318d1e95e333f46d8829d1c452b562b88ad495df1c040a54aed89f2185c01b908495a303bc28e87fa959b184c3078de09597184430a86171dd92b263218246957f00547fd4abb85a22c9a55bc17923512a6659783a915ad25964b282f105ae26fa4b2c97f05be2592549cb2505be2cc24f6ca9313da131c4f84a938982130c51948d78d823efc3c94631857e18c2377c6ef11ad2a2666782a91a5a0a9c6674a8798ce0422541c4c3095a2e2253cc4c3095a2bea53bcbe706ba2f2253aca7507660ea45b44a7595ba0e9c5764a71841a08840164a6f85824a745594a639c0e10a42138e5c8a1f44742874a4b94962b8c1d38af094bf2f645f24a57a54a2a924f3c48b13cd295611186b0949f042c8ed4a45948a2bbc1d38ae094970ecc1d48b6e948b0ecc1d48b6c8fe740943f990008aaf1d4c0b2857f0aad288e87a85ac8ea305cc3a84a1f83fe49ea509c1cd03aa027c7aa4a1183e6029c2c4904e9343012c11944d18af213424c7c2f505ba2eea493ca8505be29ba481c1f314a917360fa85cc91f70b7c52748d78206144a467c03900f5104e46783650825233e525835b14f122fe0e185d89137226c17a88be9137226c54548bf85ba2efa45dc8bb14ea0b745e048bb94ea2a3244fc89f05ea0b7c522489f94920b7455b489b85be29c243fced51e3e11a4783476d802e009405a43bb8eda0eea151c6d5054521b67368e87084a398a1c2c3851179216e3c5904090a31e2c62e483f8c421ab2187c175061d20d610080cd09b203a2404c35104ca0d52216c86d0859201e01b80331ab91ff610980ff1e9d1fc607c81268f6b33f4752846b1d291e66320841e8f2b1a9469047518ea215b23c9c0cd09451d462b585050b611c2674486d11d0d1bde1ae8aba8de714042a446eda2d21b543698f2e8db304fc89f46cb9c1e0aec72246a19c820aec705467fa082137232ac641082d19467838ed508ce3c6a0b5c7b70f561ed43d2816a8c9f1a4c22d458d8f6e1ed40c3c08f011a077a0a5c14b030e49b4084405780ae106a0a5c1870296042400387a503fa0b8c175807300be163436480cb1e0a47b42158ff10c9e03a43288b3d0bb60b8c17586c9166a2cc41fe918d1de9194603981fd0f6e1ebc42386ed011e452a327c0070212019c52f46318d2a0a322c6c1870255140e065812a876302640ef4187829601dc08482eb030e0ba454687af02964b349298a7706ba1b2454186c714fe0ddc7b78a87082e0ff4736418780e2052a0b5d003049505a60fb811b06ee06b4036806502d205ac016820d04260cca0a5c109030e052c52c42738c0a144a0a5c10905a2052a0f1c305235207341a8418d8046049a0c5c1cf0745052e43f8273030e042400387ab0f4a2f040a58ae903d6062c0c6864f259d06361b289bf137a1eac3d2818d17761bdc2d2815f0f262ee41d28f94831b0d940f681f90b020ec492e88af074e1ffc5da90a702da1a540c6418b830e21fc0a58ae9178204243d28bc30d5207b41da8e3310ae214445988cb0c622eec0c58fb3259d062e3de85872091052e43f8187178209cc084818b1786052c3d283b303c64b3c10088e683c70d943fe414b90fe061c5e0810902962eea0c5c87f030e2f0413981090f4a140c10086a90b26062c5dd83b90f7a078c7198851119643bc2eb85951779062e3de818a8a0721fc0c38bc1177e0d9466544e5838a1e52259c755075e4382243c3650fe109ce0c392cd0211079e2bb8165153106363db87b5051a031c93481de83130f948a88a30830f04240038273030e21fc49d8939159e2b347f882e905c6292454d8075031a458456484e515760d740c49059152506263e483b303ce163c05583d310ae201c0c48c5f02ba22fc55f418d80ea2b0c49c893b1fe21b2436387af0a722b440c68fcb25da105c3548f00831b01d456186a11591061e36480070f561e943d7887f030e140c782848703d616340c691610b3e28f432a879303da1f241b28dfd113d06362c680070a06061c2438f0510fe1b0c364810907e2194441a8d7b17f2) (ReplayFast.packedGroup 6 0x43f462c8383053608ac1958bee905f11fc6584613a2f231621ddcc59233211ac64b42a18c321ab20d0d183194e0f9c65a86170642309463c851d063a32b463e404187ce01046308481196901066f78c59034220bc41d8041188a0cb463e83830822075c0ed81c903a20cc41948c2517de03b419b82fc834337bc62c8041188a06841968c7c83431a1c20882a10706468a020cdfd014237bc62c861307ce085401b829f0452087c40d884b008205ec0d081a318fa32c41c183ba808337f405083e7042a08a4020846920a2325a6fec481182908ee15d823a9bdf0f1c1e5919908d2325a452d0b520ed1c8e2df87228dd31ba418a48818c421ac20dcc4450eae059c82684f7114a06e444084909ad314bc31383f89a93150c20f4cef812610242524c1d83f206b2567cced159d03e601d80f8901f04b44074795898e1e525f4c1cd073d15662b9844509ef13dc85c8558942313245084bc9819648f47af81df0d8e4bca1d8c289012a0ec25c7c7210e992d160788c7095f72bec23b84811e452bee776847b1db12b263d78ac906a5234674b8e93084e3a3a3f5c66b0cde1822354c8d103bd0cee2fd85f30ce909ce67791f70b4207ec2ed87a31bfa0cec80e87a7176e41942dd827309ca35243f542738d661aa480e85490a96014c13981df23ce031c06f88c588b22d4a3f5c0df015e065c7be90b084e7040413990ae8a8315040ef46a9a1920fe421885ef18390cee83286b3067502b6017821f0fd602b2281cf1d08ee34d219dc33b1bfa07ec2ed87a70f4a1e843d191f719de2edc2dd86a90a0520b67318e830a3a3532354c43107c2018c03980750d520d5c469838b215e20b456180df015e2312416c3e11e3e3b9c22f84771e2a34dc41680af1eae337a354c431086e0f84039807515f63c7c7738e8908be11dc1bf8f151a6e123c41686a921ae16e257dc07300ea2b0c06f80af034e065c0ef8afb1cfa04ac1bf834505952bee23a8ee51cc63a54367837f055a268c7ab4ac39faa11ec23a8d0a905b20b42fa84568d53302c03a80df059a04aa281c1fb0bb61e948fb8cef176e168419d85bb0f4e37f468d8503088235a41ef85eb0bda17cc22b86a914ef29dc57d8f0708e2349a53bcf1f1a6e119478a46a980c642bc03a80df015e077c7ab90051cd5140e28180af2181140e03a850f0d52346c22c85028d5317e42f886768a1f17ec2f986768a07018c03a90af0a1e140c0ef450f80e601d47ab837f11a62e3c744433b9bfa07ec2ed87a70f4a1eec8fb85a10ade33bc5db90650b76432471980df015e068c0d381970d66143c7be81df1bde04a468d8e5d00e21aa4737802d1eae03ec19d8fdb04da0cca19dc6b30dda2f2419d8ac314ee2fa41da902686773b0c5a284ad055a2fcc5f8833b158d2f265c88b7d171212b45e44e6f842217ec2f9820d0cea1bb471389a28d531acc8fa86ed147e2da44d386a91e51397677b8133026e39743038e6b859604aa72ecbd10255390630085f30d5938ce0fd8cef1c6620d486084589c7f17d42f686749c6747dc83286b30b4243245a94e2f89d60ff477d4a7f842229fa6fec1fb01623f9c6fe4e079efe3b1a6fec069025537be20c841d094a17d422e4389879204ec1c48de98e420d42183c3070699372e85781a89b430d6c5584d9d8c6a198a116c279102a002c410822c9ae735cc773851d1e5133260248cc89b27131c5c344df8b76170426f4cff8f161e3467f4c4d898e31326c6c7c11bdd361604385dd9b0a177c2ee8827904e09f26c2c21b10aa20542f1882904f9215642a821a9aff16e406b8bfc8e071c7c2a246398e0618e269dc1e920ad05de0bb8d3a99b700e466d4d7b84ce19f26bac2010ba9113e3b08609089e15aa6b4d173088135262f986050e21345e1f186211a2d34ee0b9802c9a4b18f48c44be38fa62f8a2a6c4a109461ebc0ea854c9a431d742b648bf82f241f2458c7d30b2e22fc45847618ec21d943044d1b819a129a0c6c0130319345e34786089a2700f48e04d1180a610c403f4cfb803a049a677c59923ed338e029844099bf038c8f34cdb812600b2669c08f030e3e0407188ce999f02440164cc98c560fd2647c08d0126222207cc0f9005931ce38f8fec98e31b7418047ad8c2e1eb262fc7d5202531363e584f68457094419b8217045620542f391e2953f07d454f4c43807a01448e24c318de21bf40af4c2d87921c843dc4c0b813a30b25fec05d17f930260ff85d4980f005c01280b6980b3cdc1254c018bfe17c435a4bff9a1634542128d3497fb192420d4bfb872a43c25fbcbf7058d1bae6ba8d6108ce35a2373c6eb0dce1ee25fcc0cf1ebd2fde067828e8dc31b8436f87b897eb17043e8874d0de21bf431f815f1fbd2fbe6398c7103bd1c6e38e871b0c112fae09b81ff202e0dd4190815a97cf0dec1bb867c97cb0dd48384be38b3e174a5f0c72124a52f6e0fc922f0f2206aa4c7c71f0a95249e4c7892697b319143dc4bd58c7619d232ad06105961b2432a4bd38faa175a5e8d167005a40ec02882ca951b093c12d8de894ff083c16645158a2a14da530ca6105ea0ba45c84a5d94fe297417a8b7c950b2a341748baa94c32a141758a60893717ec24d498b9316263401640578bee015a5e7cc4d06652f36029807c9793145c1f490c91da9011e02383f297871a5c22b4bbb8d1a)) (q (ReplayFast.packedGroup 6 0x9345b882fe87df1d442d642ff886e32fa145c6910515087684c833281db03b410e83ef086a10dc2108ba100d601d474387e1017a368c52a825d05fe2d1a610cba505c62d0260ac68f1ce92e860768ba10439303612688a6974310d402983e11cfa295422f9195180e336c73a4b479cfa2a3623a8e8894ab39f423b8cf091930334063845a8a173e346f3441587c2105409e850a912339fc22f8e788a1715242858608911f47fc05b42ff9d0e185c01b8fab102e1f741f086631cfa1f8431a845f1bce39d41078ec701261a3c7ab83e1041e192417f8ec6903b1cc46bb82571b491cc612e8a8c8d573a3412b8dea8d0347fc05d40ed843a10d4218842101da207428b83cd0d021cbc39888191586223c23b86ab1e35223e69b8cff18b91aae3978f1f0f1e3172340c3cd043a03b412d83ef0d5601dc039897b0d011aae076825b07de1aac03a92f48d5700e41e6821d086e014c03c91af0d0310d402983e1232a336c44786810d55223e35988511e0e11d478a485188be11a478f46ab9d52117c752462f8d5618ba40cc473168d1cce3718d168e633aa423b8cfc8a5b3c746ce8e0281db03b41e682fd85fa0cc41968d5285fb36c41978d3e81db14b410e8435079a03b46e78db105fa11d46ee42fd9b9e117c6108dc881db0c7c10e83ef04c2183c21a8421065a18a47258ea9060203b46f68635066e198c46188210fd246b411782fd08ea388c15c838121223ad2355c45f08d6349a317cf0708ee347a296c437079a376c1968eb28a4b0a147af421d886210dc7728431043a398a145d1dd05160254165421d886208746dd832d0f3d14861f0834d069e07547ab87af0c8a1b7c6a48609070b114c4444301807a098c05e42ff9742182210ec431086a0fbc21082ff181a184476a826105f2087410c8a55102a205c76e87e90fba322c2f2835d060203b46ae852d18563e145ae421d854e0a9414982a91a163a547148ee7065e1a4482188071aba0e0410e904b01da20542f2921e85ff10c421a8ed508421cbc28b85210d56393417f82a505523a54773878d065e18846ae87110a361b8c76e42ff8c223214399873104c2086452a8815102e1fa43ee8c8b0bca18bc1ae82ff060203b46ae8525065e223c1c28e948d5710c444845218a2e184421884351daa1ccc39882610842014c1f08ee310a23b9c15482191032205c46487dd08c6322c76585e30c6a18bc23d86ab1bee342c1078cdb01d61484606ce4d11230c743cfc3cd1d29148628b8ee310a23b9c1548219102a1fa46428a5523661484448879e90a31cbc4284a5581e2086440a87e906ba31c2430d1ff17a1207612d85038c2e30321f7c435086210dc2108c3b182a140c376842107de18943978ed5103a349c23f8f1b0f1611ac8c08f068a07108421b8431086a30ec1f786ed0daa140c772481d9fa601d40a580b723fe324a281c50308be3f4c78986538d1e29521f7c6ed07de1b54772847308be3cac789868f0f1620fa1f7cc310dda1cbc78e8ed50ca6325401b881d10c20fbc28b8c5d0f1a0f347544c15807200ec01e8c14987739f436a8e869863373c36a8dda982b1bb460a86d51a6a11dc7724c15982a1ab62fe85ef0df21ab2612c26104b6376a60ac72f1b9e35ac6938ed5054e2bb428b851f185e3c6a5f2c12f19ae454a5dcc813177201e25e1c7d50e3e1d325a4c0cb05952b9e38f8548916b1f8433b8e8690971a44821482f899a425c46f481b98621bf47ef47f78faa21a2309c13725e51786703903c8ab718a405e452f83be0d44073815901010eee22e82b318750ade34b855f08b90ad624a8bfc8567302c7e684588537157c5e14279807601448ec82671f8601fc81a867a8457125420d41a1846a0b2a0c0c72117c9043e1ad90a8809306b48c281a880830124630804106423092020c04918c2465c0248c612306329c0208cb10a36068463e818101de10440eb81db03920744019810f0fee206c18c8bef04a208ac8b241a180920c746304041809231840208c83078e0f243728315002a35a2024c279188a0cc40d08c7d078e07240e883cb184a012465881ad03020a6c62c919922fa325c2378c14853710441e383cb053501260208c83230a012214dc38305762b9a024cc25034231f460a817d039207440d48041190609e462280490822075c0ed83c9065214bc5f7903f066e32e415b8ada84f30f1c1e5827918b245e48cc917d1972325c2388c1484f3068463e822b08220f1c1e5838305762d22115c2b30536184c65c41a1865e068460a832d188a09e465c917918b20a740208c83007e08aa13cc1a1182a0cb462283c707960ad413c8c590512004c1154279865a31140d08c1508220aec45a41a18082320c022832d034208ae1938c450082320c20881d703b61e9c0e481d107921ecc5f7815b066e09445378627161e1c1c3a6867307ed06868be8c59065a0a4c62240418082068463e81d703b607240e88329079a2fba0d0c32d008331140208cb9045600dc0d08c61065e3094076917918b210440eb81db0392074412782bb04f20cdc13fc32717dd08ae62281a118c200dc30b83c7079631f4115882f07760ac410f88150fd220a4043838304fe17847f585e7194e325c18186e30a52156c0758512845731140d08c6118fa010465c803707ce10440eb81db039207441e58c150452) (ReplayFast.packedGroup 6 0x10c421a8a8d086e4b2c0b9807700ea10d4259806f0dda03f41f08053040600b40818257093e14969669240893f08d42924103913e31745fc40fd886e10c421a84b302e601dc03780750dda095c101849f020603f46f48a8d0a4a29241748ab08a4b3d2c438449f80460f84292849f044e00d432492cb1fb22a7437a92cb168e3d7a0b9c54102e5107e956825b1e8905ce20f82571d8e16e421b8227006a4b2c21a805300f2032c82d817303f20e245b8417384ae16e421b92cb00a6107c03c80cb044e00d47f78ec7185a1f540b9441f80e6229a12bc203096610d421b805307c209f4137801500462ee420f82571eaa07dc088815a84af10dc2188435096609bc12b83e1040609f401180150de5107e1f0820304fa008c00a8a8b086e12cc1378257086210d40b981c703aa1b64290827c82e7080c0b942ff8a02127a101c20f005209f20b9c17305fe080c324841e840710dc7f792cb02e6080c218843507c2095c13e82cb14a6005403986f395161b6637692f11519127e09e8ae6883f10dc96583e10b723d7c34d8aca85ff10dc7f792cb02e6080c21a805307c2222417f874b083e1c7c3a687a7093e3b1c89f854180d6229a24fc4350862095c13e82cb14a604f42a4911d01c62d4a17fc435111210c4324825715ee21fa101c435086e0f840098023004a09f411386490b723b1c01a88f31ebe0a04616809d01320a1486b87d1153a41ec31c85e10dc6144a0b9c43725963fbc259843507c201dc03a91af04de080c11391910c9200d40b9863905fe0e1481e809708a23d7c34e918f013644b2228d19101320a1463881de812f025404b869c85ff10dc259826f0c9246bc1f081730c7201dc03a806f086a10c4029802d0dfe089c01a919104064b2c7f780b505fe03cc1c4911d231e14dc7af869b07dd0bfe0ea82ff207a1c7c37942ff893e2d4a0b9c437096609bc8d7807500de01dc218843500a60f840b981d505fe00b405a845101ae14968c787210db1114681e871f0a92142446242ff84de1494068903c82e709bc11380350c92080c8d792cb1fde0f8444d88eb02e60bfc2a084510dfa169a0b9c64923220f840168389223a463c7af82b30d3605cc2b486fd0b6123ae44d826f044e00d410191af25960f8481e8f650a4a3d7c0168389231d226e13792cb111240f429280b516a51496101826f05fe14922a0c18d012602746338fcd14c2495444f889b149e2b8a292c3e1235e09bc32486fd0b62089c01a91911fde103c7ac8c7916a6115c04d80970a8215a217fc227006a080c292874d0f4a1f442d88385207a31e417f8b5311d61b5404e8c6714d213245d2438581a20e12292c6490f5e1c8438f918f1fb21492565c6f50e0a1822306cacb159a37043068dbe8dfb1bc437e860898f346448ff818718e3050c8c74b478e0a40625a1cb430daa49925a1ced90da63bb2546ca8d1cf91486089815a8967295425980730a4234645a34b2b840203a2290ca55096601d419480ed0a422d0c547c2e31755148621a8329096629545478075007a08342188053102618a418f83010a42095c5958b41025a1f3c8448a8d951a398a547c07500e600f4106843500a618a418f83010a42095c9784a8b8e424202259c4b3114d29ee0e3815a89670ca4076803d041a10d421b805307c201dc1318223150a1c1c7f786f50e020cb418f8a610a421bb42598ab102122eb45348b630f860b74096835b16aa43641658b89038e2edc5d284bd211112ce9668ff10596073c0e3839f176e0ba45248a8b14f612cc5474a85950a0bac92b4c61a1b23d92622c40f18773d945a94c29820205c486b85e0974344745b8cba101d12d1e03a807315351aae0768b4284fb09f43558b470c1e095c21a843708421bb45b88f1f1b9e14b4154803718512dc621b84350dda09f43558b470c1e095c21084751bba383c01b86350cc62dc44638d37103e2e84713821a84fb2d1c61d8475086a380c3558c3b0da22d1c3078257084218d433188c31052208413e8c4498bb10d42188c59974202745a94c45886a10c471d8ba1158509f614c827c987710d478f83e100a608345a384771a6e336c615c45f1e292dc6645909f1f1d2d1e5a384311dcd2d1e2188b4716e20abc14c82ad1856362c1968e1e985710c46858ba18422014c1f08039199d2dc65a3843508622dc41088c2b1b722e84618c4631b6d30ae5b88211086a10c402983e1007a00b476a809d08c63b2a5b8c2570d561b445b8860d084218d433188c31052208413e84311c5109f615d868723d2002413e4ba1886210d46dc805307c2336c91c4b71886237da5a3c2a90d561b4430682570862108410c88170fba198c31a8df68d5710d4218843705fe10c421b843500a60f8401c8b47005a08445b882c7058a3c143d281c70bb61aac76c8eed0da6246c2648a328d5718142f98b510d552dc65b88f2f08ea3c725b8c2111db237e47768e2b0da60aec4de46ab96e21aac22f8f1696e32dc47914b4781262d1c7918ed916e311a47844b4781262bee3558f2e94ab10dc21a86ec85ff2bec69e8afb05fe34aa355c47514a90bfe57d84751a1d095e21b8cbf05fe10dc12b86ab086210dc12b84351dca2d1c23a83291cfd2d1e12a8e0c8d57384412a83290d55095e21a82ff0862095c6fb8e0308ea383a52ac4631d9d1d46390835485ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x372379c00102561a3404080cb0caa014c2838ec702860f2c5fe8df1089e3bdc03f803f1f9a435c07391e70db24b247fb91dd106a007c0b983fb07c216345fa870718462352346c001025632ac1f0868d21b2035c7e686c920c23b1c2b188a68d1b0004095805317fa141c06588a68b1b47747a58b130d1a2c722b1c1430dfe3dfa227ccab00a60f8401e8bcd00fe032c32a81390a0e113c5fe4507a1b247b4165444f9f9a1b2476386ff0db215220b9ccbf0de605cc22782f107c20004655812b0796083c5fe86491d8e1b6440d808100a63bdc41a837107f61c2c8f087b90f7630840fa8f4b16fa2eac2c684ab241e2bac86b444f82e6000465f86f30102014c77b807f007e2dd4964812b20c23b1c0a186d90a922ff441a83710c9235fc1e58cab00a60f8422781df01d20ad446a85291845113e2a48835041e0f2c0e180e703f222241dd873321ea141c22785630e0a1f5a2b1c7b90ac61bba0b9c3e1025632fc10780011afe19248308ec702861b640b985488e731e1c3be87b88e67288c2d841738dc618840b947319e66214c46d87388dff0f2c0fe806703be447404c8bd08de7000465f90611d8e050c36c854902562ff47e68d7f041e0f2c655805307c21bcc0fe88a68de7077c04c80f906da056a377c6e70a251a3658f8b21152e13340f7868c8db3191439591888d57058c2c483ad015634ea346c7cb0cae10b22f0c3ab0ee5163632e842c8b0b15cc2c4858115f914b609c91708a4b12042358c9c89671f543a6447988f233340188db688f300bc01b8d04882b191438f9188881f1cc46c1881c84e311fc2358c9a806708045db4001825600041388033114e3c1406582cb0d16188437a8b36872f1a2c34687b8871b20645a684791a150e1e096835f22490af60c38c6e84e300cc101c12b114e052c5a441e1857a42b48ee40338066229a0b9cff10c121a447af414f86920e5a080d0af03f2077c07480af1ead03b68d486b28067000403a85b91d8e014c324874b2322083c01986b304fa0f8437f814b0f021ddc3dc87250c421822019c033000201d4763843701da040439081058fa21d32080c053086a00040358075006603b42dc8ec70c921d2c10783e10296416c080802d23ba05c457541019d8e16e43248281013a026486b8a9d0bc23e14377875d0f1615aa076c5b904fa20fa019c00100ea16e413e80cb00e6014c324874b2322083c21a83e11fae4af40768023029e416c8ee817103be078410081f902022a740198733020900ce01185b907c2083c3248ec704fa053c82d91dd06de05c47eb835707f646a408b8325073e1da4019820305c60bac90e8270806705cc1788b9b006634a2080c0750b7203b4000810104fb1a2c348905a8203008c7638f7f020216e4324820f07c2053c82d91dd15d61aca138c2e30b0a4972076c0750b7201ac02986490e96083c000843507c200b42a0814f20b602740768a9c829f052c00386fd0a7103b603a8ec71efe16e41f0805300d6083c01683470c924af41ab80cb00e61d2c8c8843520b609c41408ba1040207e4076820305c60bac54c8f330f9e2a6c5978ad7109e053c0b1884916720e3487a8757167d080e17182eb1681040e6d882a719f903b62078357020603b20b9cb1d15a6332c59141038f9a0bc454b8b1d162a2c44569814f09760ea458b8a9f21ea367a076cb1f15622dbc5718ba50752058c8178fe31722213c87a884920e62e7a000c4350862014c1f08203020605cc000806b04fa040c00080cb082a040c0008a55019601cc0b983cb01da0d5c02983fb0c9230fc3a5836f15620e1c5d581ed223a1f245f2820103f22e6c5d28ae30a02053c5c8427d84fa00b4324874b0212416c8ff809d188a2a721c3c10300022954065807302e603b41ab83fb082a2ac43248c3f03da3dfc1b78b9b00672f945d54001886a10dc376800101da00cc0ab810302e6014c01d807904ca43641c38a68893f29a49258ba4806730340b980ed0066099458f4033800205cc0818437086212cc306842104fa008c0198257093e370422f8dcc893f11d461840338046095c57d849f08ea118c6f98d590c6a00cc825449f985637ec2928d6084af43643278256800305cc08182b901da10dc21884b30c1a10d421088a7049a099413e86ed0002373c78e849f1bea356c292c6350066291a24fc0370436205c3ee852c800310d42188437084218340008db91baa48cc7cf81a308fa3742000c52d1186231c410881f0436000401b8df523d23b620b9c17302060f2c0768203096610d402983e1093e01ac06584150c924af429286c921ae22247e6809d005a05c466f8f4a8a4b040c24f80cb082a19240768173257a01ac10184b3086a10c402983e10a4a00b462c905b18ce038c2c64541850a1b0c82d452582e6040c24f80cb082a178402986490e960f2c259911d01c63d2a20ac1030406014c13e90d905961ebc3cc86c3000e105224fd26d02e703b403a826504fa46542598f4a820710dc21a86ed025601d429240fd94a20b7457440ed81fa03b403a8173086e12cc076810304dd107e2348e7281db03f42598435086e127c20f80ed151d127e21a84370dda03f435542579eca0b1a0b9c0ed1175040e21a84370dda08d403b80fd086a10c40768acf151903f607e8437086a05cc03780750dda4b2c447852481fb) (ReplayFast.packedGroup 6 0x1fa44438303081a0e0420287d901160a3c714436987ca0f7c76e825f01e21b746dd820507c63b2c1f08ebf09f20f542258807043e20544438369081a100c202838f1171112e1ef83e51dba097c0788dbb09f2112c731832f0f3d112e1ef83e31d960f8475f842100420f5400c815723b201ec03f8df704da012c77283eb084e342c0728ed487d708141f5425f87be097c72643eb805e022484d438f88961f6212fc319063a0f7c10dce95079a398a10cc2050c2a1a148a0821e842f13e4210802107be00641f183e5071e097c03e824d04363b2c76e8dbb0a9e085c1f283df1dba0f8475f80190842008403e824d00f6146c6ae81571e8e0c8472682190c223b941338df707d60cdc412883b168908661f283df1dba1084010801900f601f428d8d5d0642393407881571e8e09341f283df1dba0f8c765854f07c23afc01085f90dba086440a88210fd2221c1f58b4509f637dc19a83fd04961dcc4c843ed8fd208141f283df1dba0f8c76583d50dba03c445c83030fb21a143448381011221521f5c04b0c6e08cc19b83838642393210dc01909f21084010825f00fa093403d838f07be0f841f283832016146428f83eb07da3bec6b68a4f0436109440a8f271042099c704804b0c6e08cc19b83211ca10e0e1c783e307ca0e0c2338f0c870713e41c7802707c20f8c1c18ef308463c1c23f92371a3d0e0e27c825f071e1084010801900f6153c2c883e507be2b3212fc38f07be097c2398dba84bf0e3c27c842100420f7c00c83e307ca097c03f824d08e63b2c76e854f103a085e2c8853706420cbc7268e9506d21b74078888d107a207c181821704320e041c1802f0c2a21567148d0b10963b9a2c8c3e307ca28343cc90db0d1a159450c81c30f42175c2c8481d87ca0f7c76e851b1aba0cac197879f1e8d11ce1ef83e31492119c23980e51e0d097e1c784f9084217c42fc8071153619e41ef83e107c62a7412f881d084e2154761425f80e22a3c1ef83e515963b9412f8973159b048429b4acb953a0f8c21284671e252a761ef83e107c62a7254dc38f09f20f7c1f083e315322a6c54ecef308ce3afa54dc3e107ca054c2a383df02ae14dc54d881d084a3b7428d8d5c953701c44b98a0b07fa27e43b99037197d2a6603884210be217e41bd867a951f10842f883df0bf20f8433c886c871f13e421083df07c20f8c6ec8ee31dfa108c2128f1b1e560e3c42ac0e514910e3e1ef8ee3006e185c1f08efd0042009c2ff801900fa0934136826704363a147058815009618dc42a882105721a841198291066e394c1c783cd1d612a2e3178b3d1d96119468547b587be0f8c3da4a559802198e88d86631d9611c46854a4996f22924765846f1a15293e1f28e8302ae35b2511c267206d26860138019186d13e652a802b0042009c00c83e107c6262c27c843f134237246e18dcf091626443b98955130e241c17089a69343009c01580210032262c30185f10bfe17e41f183e515da268431780b70f7e25541398991132612bc78d8f19034614746b544f9804e00ac0108019131629541ef83e107c6110427c8ef3246e11ac68a466388d2288a27cc0270056008400c898b07be0f842208a550cc6185c27c466387c637240139237149d13e6013802b004200644c583df07c211041f184f9102e1f7491b8c4b04ba17c42ff83df07c618cc33186d10d62446a52ac02b0042009c1ef801907c23afc6dd898b0212295421f8ee504ba18cc3088963043201d440b89070fba0bd43314a5587be0f8c76583e11d7e3b54250848b1321294e0178d8494a317c42ff8cbd1e95293e2358cd09493119c23f8d1e948f2bbc82d4a238902347a50ec97507fa25c24f5c305069e0d343d48be893b30bc417189a693af39d41e68ea493430f8c1f284670a323c324cac6371341255e4eb8b6b144d25561f083e309ae1e4a4a2c3e307ca3482479c4d90f2515de3cb857712b923ae2cb8798918f0ef484348bb877a0a3a454c3470491226e1f083e50a8d21f61f183e513b222fc4f5487182f616b2427c6b118cd21264e88b6b143920fe4858b6b122520761ef83e51e563c9c28c8ee49037206c51b87cb1479206e3e287c7146920661ef83e5024a14da2bbc57714711eee4a28b6b12a915de2bb8a308f4f17c42ff86b08f330f8c1f2919e8f2f1e5c2bf858b14511e5e4ac857512ad16463cb85910b16283a3cbc9510b0625623c3d06310fa22a23b9c6c90ee51df61fe879720ed1dce1f083e301ae12a23a5c71f20391cce1f083e50272151a37fc3df07ca3c94771851d1add1bce1f48ee28dc70f7c1f283e90dc61bcc4ff89fd0af213ac76f46f387d20f7c1f183fd1a06286a371c3df07c20f947608ebd0a36355a346c16f21b516361ef83e311a9158e50a82eb132914be06b8f5c8a0f0c146f4444f86ea414a1ddcbc71b610dc60fb910281bb418486c91b68003000406e867d0c7a4624095924f21b23f0c06b8fcd0d922e8c1b885ed051e0dbc6f8437199560f8400992c90ac62f3206ec053000204ac34680810196141c5fe8fcd01ba05ce348888081bb014c000812b0d1a020406585071d8e1bcc1b78fd70db23bdc5fe88351f9a0dc432a807f007e4b24227817319560fec06e849507763fdc90781b315d61f5a06ec143010220d47e680cb25920f2c7b088d50a5e15242c686e30a52)) (q (ReplayFast.packedGroup 6 0x12006c43f0cf10016002808b00060bac168802f001a085c1038204842f022c002800305a200bc006800907c20f946eb8dc3168a20dc3ee91751bb6081e133842a805f00241f083e5040e375c0178dc2840f185c01b822d0411003600483e51b02382430b8b4505f60822002c00305d625fc19b808b0012000c1f2835b05d60f3400282671b0238246f68bb5065e350a002c00907c20f941028dd71bb6001400680f10c1e1fec17e42058006009c2ff83e50c2e0a4c1048815102e1fa43ee82071e4e390c07886dd0409081e01385ff07c20f948ba86611df638c42f280f1040b0a3c1c0830281170024001802707aa0f7c1f083e51d7e3b746dd80f10dba022c1028335066e37dc30382671dca0a4c17586330c2238a4330820b118508161ef808b001236ec1f28edd07c23afc0018b45106e3d6c3ee89951bee04341338ee50c6618441758660821b10ac001408b87be002412d8dba81131c841a7402f840a2d12004c009000640e413182691fb6009c1ea83df07c20f9418f8331065a00bc7438e831cda395c4168d4d1c92379c3078635052a197c07786dd1c423862017c32d207209347ed83e10112022c0868337005e2d1477f8205906e3d6c4ca410da072098c1e68dec805f00243078635005d022e196831f079a392a017c337005d02261f283cd1d5d00be10380032072093401385ff07aa0f8436e8b45106e20ec7ad85e9132a08bc13a82b9051a38c2004d03904c609a41268fdb07be0f841f28ebf1dba3b947318df70c66012c18f8e4d066e2d1441182328007000c19683df0012000c04482690435002601783e301160024752408b805e000c1f183a50652275a017c46b005d022681c8002805f000c81c8003004e0f7c00c826b005e342c77280b707be0f8c76583e11d7e01d40728ed50f26109c4f3402f805e022403a898c8113241c17a89a6805f000c134826b07be0f8443683cd0012002e74e84251d6500261968003804200641f284f90842085c0018009001600bc126808900f6051c0868425040a3a0c6d18cf113422ed40454205828e09341f083e504da055c0068f27176a35c2086c14707c20f9477d8dc31cda055c5da8d6281130f84044826d021900be210802100320f8403e8089005e04367368cf108463e6a044c3df07c22ffc072800e805f00642108021021a01fa005c003001213e4210802100320f8c005807f005e09b47d0400b89f2000c044842500121084010801907c6002c7898e7504da043654c807c811735341368d708113000c1f083e308d63bca017c01909f21084010807b00060f7c1f083e3005e108c2128ec301ca312a017c00307c213e41ef83e31de63bfc2148ec301ca11ac5ff400f9d86108c2148efe801b370c2128dda80130f340048217001a00bc3c7878b1d69003600184f90bfe0f840068e9d084a3acc23482a11d690036001821709f211ac00640098006085c27c802700320f841f18ef31d4a108c2128f071e2600243c785ff07be0f8c007402f88d2000a006c0270bfe0f7c00c83e107c600340048bff001f0a84331400d804e00641f18fad0c5d002e23580028013069c7c4400587ca375c28e82fc8007085c27c842107aa0f7c1f083e307ca3afc7658edd1b76022c28b825f000613ac27884f3000a342c00584490011002e30185f107be17e430a86111dce3b941908c2f0656393413c874b0e7e398c6fb834f066e2732004c02f040a0fac10f84072281001612f8401042d000e12f821707be36ec0458517040a0f9476e83e31d960f8475f84f900560f540058ee70c2a1a140028009000600bc68581a320f205442a3810d001a2044445883909f60ff41ed400d8dba0e0a004c3df09f236ec0058ee70c2a097c10b808b07aa0f8475f83e31d960f9476e80050d0a145c015800f043e002404488151a16068c83c81510a8e04341f68382800b1a1430a800d000a13d410f8219102a0ffc43283da8017097c10b83df1b760f9476e83e31d960f8475f827b0802342c017838f0bbe178c2f3821f102a1f6c44384fb0016111c1ec438f87be36ec10b825f0802342c017838f07ca3b741f18ecb07c23afc27c83d5001e03c41c14401804e00647d4427b842e097c1c783df1b76022c28b820507ca3b741f18ecb07c23afc27c84210c0600ac2f883d50bf2100c1fe840509de13b420083db001e21dc41c802f0fca2044685861103463b9483c8321065609e461781471c9a398c6fb872f04f50e3e1ef83e31d96009c00c8089071d10061ef83e31d96009c1ea80190bbe0fac1c7cfa91a15097e10b83df04be3b9c1b4c78b1801003e102836908020ff400787d9111a20541c74369840a0f6c1b4887710e6101440f87df071f1fe427d4369801e21dc1ed425f81160f7c10b851707c63b2c27c84210c0617c401380190d3e097c38884630cc63b540728ce50169097e27c83df07c63b2c1f28edd1b76022c40383d50e96043410c86dd1c9a0c6418e879f105904361ef83e11d7e0ffc20186370c6627f46fb8ee50ee6288a045c3df04be0be46dd821709f2108430185f10bf20da430a86111dce3b94045853304f230bc6fb832b0e7e398c1a783371395022e1f283df1dba03c41028421004200644038d5d01161fd440a810d22ca051c126807e81170f941ef8edd01e21b741f18ecb07c23afc01385ff07aa) (ReplayFast.packedGroup 6 0xe3e4dc82e1122906e640d838f037228b417a891487a728b416f89b887730e04148820510360e3c0dc8a2d05d6266a0dcc3b90ae612bc0dc43b986d2022c1ed84d1141d0e3e3cd86bb146a28b40fa84af02ce1562102c81b06d2022c4fc8a03140e27fc2d98897098e15c43ab82050b8a1c5445788b31182236c3668ca0852317c401385ff07c20f8c3b987930522000c00480e5109d0da630185f10bfe17e451e82eb133d02ae055800285fb2bbc5a442798be2009c2ff83df07c61ac491b8662845f1f4c473420787662012092c3e107c609d2078c2eb0005022e386808a814b032c0d0408b8be2009c2ff83df00320f940458121014a000c00485370b42081a052c08b014a03c403b8125037608bc13c82e905d601c448e42798ee60ddc301802b004217c401385ff0bf200644c5899f132225f41ae8989046a408c182828f21a106ee0dd820985a20bac4df41bb934e0b7c4c34125947e0bac4d640f181e204920dbc6bf0d4d04964ec898281e3029404587330f8203c41e98125130225dc3a98575041206dc2058962836f25bc1f083e3036e22ac2e284ab096a1e4c4b841b792de25d438985b3112a0bf44b4813706da09e44b884b50a7e06dc0dd855884f30f841f187730f262b2413c42fd912a0f841f188bd183e1ae413a8970841317c401385ff07be00641f18208824b04941788a3c824b049432e83630e6208be1da8002824b0d8c0fa808b0e6617c401385ff07be00641f1812513d2082603980b70d6a198a092c7c10e2620642b791b081e303c449f82f112b503c609280f1014907a63b9896481e3162c0f480270bfe0f8c1f28f971b1a1d4c34f82fd051e22fc517897706c6332a052c08b0be217e451b8a390412256400183b901e20294038807312f219ec4f7865d1caa0c7475940a581e2000c4ac80270032246405980a519fa0c746734209946e206451c83d314521d4c2da83db0f7a15bc51a822f07aa1a9445e89ef119a195c26186d68117022c1b4820912b20e3c51483d38b361a321c7c08b041228d40458209146e0f6c51c87bd071e0f4c2b783d487b70f841f287130e2a21221eac7530b6a08bc46083d514061dcc4aa83d993760b8448c43d5910621bc2588445171a417a1e9c08b04120da440c8958871f28d451b89ef0cae47d451c8c01222108261c78208875f16dc2da8a1a871f168440c438387be0f8c52a436982f60822103c6af040d08262f885ff041108161f083e5138e2dac4fe418987c20f9441f41258772000a045c08b127a29040f787c7024a08143468a31031215cc82442058f8e07bc1024125811629043e3893d03de257409282058ade41240c4c8af11b60d943e383e107ca0622092c7c703de0f841f28365024a062639b8c0f0e2a255a092c8e111c622cc42c893307a606241d489e48117022c1028124866f0f841f289af16d626da181c3e107ca1c4c38a87ba840b15bc001800901e207d41da82051b1a0c741548d9685fb000c0048e26840b07d41da8db105523632092c3e5020e0f7c29b408b840a022c346812506060bf434687c1066e15d4517893503de0d941f083e5187a12e450d8b6b139d0cde01385ff1aaa0ef4196828f1a820a4c6a243038d1a0ed417ec7c10c0617c42ff83df0bf20f8c4d4899b03de1d4c2ba90491abe359c45688cb08d21dba102c533000603c46a3831d076a354a045c5c307c60f94001808b040a0c841978e531c96162c3cb83af117e251a17dc7cf0f8628e2150c9bb05be28d213dc1cd02b509e61f083e309ba139c13ac0cd0951097e1468c66846707f47f3422f8d761af45018773137508b60b284450aa1087e26488f484371114790421993be22fc50d42178ea61f0c3b8420781763d2a078c2f90012000c2f880270bfe022c10382170d6a03c40d383bd051e319a10bc0090006009c2ff878b14ca0a3c713420787be00241038dbb07c6372410b84691bb9085e1b4808a840f17c42ff820704131ad4104420b85260a9c67042098012000c3df8f4a840f022c001878f042d03c610c808b8116082c1ef83e5065614dc2b1408b840e002400183df011636ec0788209065e0a9474a40f187be0f8c7658ee307ca3b7400291d1111a20f41ae8b44811700241f1808b1b92119c6ec408b800a1cbc17c8009000603c419782a507c6022c75240f18c0617c401383df00320f9429b83330e220f0c3c680bb0b19001600280f1040e002400183df0bf20f94105832b064e14dc50b837906de1d243808973187e28641da8a9284170cac104c3df07ca081437f851b0a3e3b72078c005043603c4104832f1cad08260048da3054a000a078c00507ca086c74186dd01e200246d183df1cc6185c1f08e6d004e0f54416822d0e961c1c505821f13b208242818973102a100c13388210416379c2858878843f00246d183df1cc60f8410f422d87ca0f7c002882d0012368c73183e1043e00141f28e830dba03c40048da307be398c30b83e11cda000c01383d5045a093413382091bce205431b829304163862116c64d0bf222d210fc86d1d0e0974281421b864e086610c80091b62000c2f885ff055a316c6ee42198006085e15280030be217fc1548c5b1d69081e1ef83e31cc639d42338e84840b0f7c1f183e51aba14dc6b28d6d1ade153c28c85908117119c758402f84b609546c0400593b2))) (q (q (ReplayFast.packedGroup 6 0x99c91e81ba81e3009c2ff828f0116000c965905b041103161ad836112d10306055814706ae009c2ff828f20223ce4868835b018902ae055835b018203164ea82f5121503061f283e3117e0d6c05589cf0b6a03040f683c7028e022c0158021018a271c07880cb13aa05944e885bb0e9608044098145139a270c0ef812f0b920574442416586b602ac1f283e3117e273c06289c70182275435d81ed0976237c455887b088a1242062c77301e102ae0b3808b0e4203041b081ed07ca0f8c45f814706ae0f84283830503c604a40e681d5011205b411a80ab018a0bec0c284a9037e05920c2c08b0a0e073418280270bfe08120b2c9ff1406079c4a640c581160d5c1828089046a3ce40458357060a022411a80c513660614062c3e107c623ca055c167060a0d5c045872103c6141c0e6814703da0d84060816d011208d40de870707c20f945b581250156031424481cd07ca0f8c45f8147005600640df8127129216bc37140c5804e17fc0628950815704a41f283e3117e0ebc0f680ab02ca202c44c82190afe081a10cca27143227d427583fd0a75081e0f6812902ca2034451821a815700ac0a3801902f6049c1f283e3117e0e041f080ab141a21f408583fd1ac506f60458305011208d41f283e3117e0f4c045872103c60bec1828089046a141c0e6812907ca0f8c45f83e116d60ebc0f681bd14721d4c0df89590aee05941db87e311d21dc20dfc0270bfe03120dec08b0e42078c17d85070252079c0458305011208d428381cd004e17fc146839b077a250c168894082db022c1ab830501121c840f183e507c622fc4bb890113061d4c0b689790aea258c1da8f9682db022c00c881323ad059e045814706ae036c0b38305011208d4808416785ba0ba44c341258faa3aea062c3bd051a0e6a060c36103da0d6c1ab808b01821dcc06280c3138e25c411a8305011103161ad80c513aa0bac4c440c5828e0d6c0f6836101821dcc1ab808b0e420c140f18089046a3ff44c189010f860f841f28b6b01160c14044823512ea0f8c45f89770e42078c4c18147003225fc8eb86bb0ea606fc0de808b10261c1c4bc89730aea12ec27b84eb091a1f9c29d40c186ae022c07887210182078c06240c1817e022c01385ff07c20f8c06080c31366141c1828206818b03c41ab812501e202fc1ab808b004e17fc1f083e302ce05b44848507060a0314103c1cd095208163d5906c82db022c1f283e3117e0f840b680c5136626ec4dc833710261c1c4d88e2f13690316062818585be281a0b6c3e307c21e4c26c82a0824b022c01389c1123e0314283830514120734092808882cf03c41ab808b004e3ce40b389bf0a0e0c1406281cd0112281c092c1250f5618c41d1416787ca0f8c45f82df13720f343ca40f1935e0b7c4ea40ab87c60f9410c408b86d208140788185103628d41f283e302ce278c45f808b01562da45168207095615e40b642078af20f841f183e50a9a281c257816c815703c40c28a3507ca0f8c0b389e3117e28b41f080ab144a081c2a68a07095e3302103c0f107ca02ac5128185146a206c10283e302ce278c45f8a2d0af20da4255816d8b8a22bc46d83e107ca2dac4ea87150e6624ec1af8736815703c40c28a35103602ac10283e507c6059c4f188bf145a15e41b4871302da12ac2e28863225e22bc49d83571132224c0fb853d0a4604a4083815a82db0814078816713c60f941f188bf145a15e40c2808b07be05b476f8ec91da6169c3c584631dc105b61b4820501e2059c4f183e50156061451a871302da022c30185f10e2246a45758319064227540988fc106ba352a0c2c0ab0116180c2f890590e2102ae0138019017603c44ad80ab01e20f941f1816713c622fc516818514e6281a0c2c0f1040e28d41f283e302ce278c45f8a2d12b6059410285790116009c1ef801904f202d448e821f0706079405388030fa6061449d8733143e2da44f983e91a1109e61f183e104f21e4a10fc773137e28b44ad81650b6a009c00c83e5016a24740f280a701821f8c094889b16d234ba103c0f107ca0f8c0b389e3117e28b44ad8165040a15e41b4808b004e0f7c00c85c30f8e406c2d488ab10f6081c4df8831140e0bdc05a891d0522029c686851d043d0bde10280f107ca0f8c0b389e3117e28b42bc83df12aa1bcc4f9420787ca0f8c45f8a2d0ee6281c2578207134d0a461ef83e307ca3c3c76f846b1a610816045856282cf059c04586030be21c420dcc3e91685059e0b383e51ea6009c00c80bb0372059c3ae87990702008400c83e50006002452883ad22562bc20dcc1b902ce1e642b78945039e0f947a988eb07020da44ac8303040a24fc1c7829105ed0e3e0e781c3004e006405d80e886070f841f184ab095e128c4a642058f8e171445788db12b60c0c32c83630e7506e60dc83e502ce3d4c47f82e9128106e60b388eb10360ea40b3894502ba23ac0dc89190d56241a0dcc6030be217fc2fc8a1105d2264a0b3c167004e0f7c00c83e304f241943d380bb16a506262758de482cf0ee41b4808b07c20f940dc82050ee6062450a8a35145a26fc48e88970b66059c06084c903e628944818b6b116e27544078733127506260dc82050ee60e3c1ec87570b6a1dcc40d836907c20f8c2b984c70b8a22cc0c488c10d7209e425041898e261c5419b82e10311) (ReplayFast.packedGroup 6 0x4752129c42304a6140a158c05104ce41aa056c17d056202b2211c423190d0d9e1b38c16885b205c3ee8c8886cf16f42e0845f06cd10ae2f78676884710142a98cb2881b006c03e4405880a32642338c8708c210168dc84048817188c35844078022464a202c5bd0b823f4465d8483182d05b6096816c88071b1436082e088032ec411a8b990442088c0df82fb07a90ffe38c8de487fb00e486642e18e0a1bd410f42d383da1f244b040bf802e02fc17082d28187084c10780c284f707dc82e811d04f50b4e16989a287db016c8f543eb875606aa1f2c09d0d360a3206ac0d500590f8e1b6905287c3188c7dc43df8b2a175c0e290f487b718fc107861b0e8a3dd43708699043d003631f8267001904063208bd88007000c08043d980061bf21eac00321b903e600180f887a7000c3f543d1800618e21e7c00319b50ee6001876082ef000c0bb43af8006372a1d6c00317a10eae00190ae8737000c38d438f8006284a1c2c00314e10c3e001830e8707000c8594169800605a20afc00302bd0e0600188e486d3000c8a5433780064532064c00301910c1e001908c8607000c7da42fb80063fc217bc003219d0bbe00188f885d3000c7ef42e380063f3a16ec0031f910a860018f568523000c7aa427980061ada116c0031e9d00b6001802c843f000c304421b9eca0acc5b38bf88433000c035886101d1082615f8a86840f075408d815a840b084c107875083d30d7c6a841e78f8617820f2c4d919dd078e01b87ac83831f3c2e641bf82760c1a0ded209002d06ee0488bfa836b1b041c2418b80060ae400b903a82931afc0a441899666297a0c2c8d71a3505b61b292fe82cf163c57a4163819a22220aec14d029f0b4400b414d802e050e16f89a281e3084c10783730111030e490902312cd021e09c898e802f050c00b80871e0a03c40a784bd1235021e0a180871e0a02fe48d82eb1209021e00b814d0286057417a8381029e25ec05f80c303e6021c107821122ce0b143d786b90f56073c0ea81b513a6058c1ab835b06ba46bc49c8a3b00ee493c4c789f10efa28820b1c7cf1e662a7c42b856f1106124c24883fb0886152c2b58a2114561c6409881c082bb050c17a8213041e08448b382c50f56062c4f0414f810e281200bc017028628cc78282f5122d05360a18f0505e20bbc48d40f1802e050c043814d01e2245a0a6c0170286021c26984bf140103c625d890c817f268c1d389e0810f035c3648a7e802f08441078143058a459c0e387a51e0a08340a6876d0bae005c2cf8086802f050c782820f0422459c3d282c5038e05342eb876d041a005c2cb80879c822a1a00bc0170be60fe40a18f050422459c3028b51029a1db4014820d0a2603c46338b53133216d400b85f307f2050c782820f21b208448b387a50f560b140e781c70c0a2d4410983a3029a175c2b7876d0f5e06d40ea80bf0d7217ec25585491fb2053c0ae84eb010e11144e2890d13b6252c09881e502c63ddc46e4087841a083c10884791a3a38dc6e38e011de20a5c043824f02cb012c2ee415d929e24444e489f703ca04c4116414f93ba254c51089fb0eae11143c3414d8f4a403c10682110b4639046038a868287261417589bc821b331c14b8d8881e317cc062c6010d6103067208c668157000c06683c902861cac40491e70ffa022e04780e88057318491e40278c7e099c8024019873e0e6c34c91ba80131c7432540058ada159c3ae85b08007000c175810d004e0064045860300560f8c1f2874b000a0c5445f83791d061c1c5b4400581161cbc0028009021a00641ef83e11c923934727826d1caa10944f94009821a022c3398009049a0064045872f07be0f841bc8da31cc639b460d8e86804f022c1b7802712760f841f28b6b144a04bc00c808b000607b40a687ff0156214c4f183a70e023f9451f40ab8032022c3978005060a3922013c02713e601dc0864027811606041ba83e1003217c41ef85f9084221b4133867880431c640c440198032031401080c1084201f4062808b079a02ac013801901e2000c17480b711fa07fc5e987b500122942078c0f10ee603141e883cf01821084055808b07ca2a040a782f51276281c6398be102c9053e3b980c108422a04055808b07ca23f44878919123a31cc5f088df1226057448540f19e720316078896501e207a40608421011617c42fc80c50e96080433c814e818b03c40f483d1079e030405586030be217fc2fc83e107ca059c491892f126e09841ac84b5085a24ac1fe80c482cf03c40b381e901160f9463981fd029f032c1e580c106ae022c39780270bfe0f840048005184a4b2c50e905b05960a3c6488e4f029e181a0b3c08b07ca31cc07881e907a20f3c060864d00060b8c4b88979143a12d421640f180e203c20b2c9d5146a2294512415da17641da078c0ab12520bac49d40c596d624c2060c0c501e201d406040f1818203140558071125903162f880270bfe0f7c00c83e3016e03c2060c0c1018903c63318c5b1491031600189d908150306060896f05e227ca060c0730156248c178893a81570304055814706ae022c1b080f11026255403a8ffd018a25ac4bc872112fe1aec25d815d0c9a10fc3418003001239c20aec1ed01161c1c082897313060eac2c187551f2d03c60a38019004201fc06083570156009c2ff828f01e2)) (q (ReplayFast.packedGroup 6 0xb9c11084130ab10b6e00c8223224d002616d800916510b6e00c82db001249b406582cb000e3c0a004c56300320884111800905b601d4966815d05ce0574298811507a9159e96a81608ac701d4966801904420b6c03a92d48a63057416583d5038e447a283c385227a0a22176ce2505323ae2004c0191fb60022157ce1f05323a62004c51f0a0e0b6c2b180750ace2694157815d080201dc00c822305da0f342b8843508764b2c00486f5203214c22b8c50705b6158c03a8567055e0574200807705da1c1c4d290d900323d9455e8b5285570aac67045078032088416d815d0a3e141c2acc2cb07aa073c163855905160c2c8d445078d8e141a2b3d27521ed158e13480188ab73d9433145598c4a455a16dc41305b649b22a9c647115115461558d368827098c00c42af855e0ab41558cf685db13dc1768412855f33a41578e5a8a97388c14b8cfc8a63265c1578cf885b70b6c00c80751e0617ac83742db85b60064298854b0a9f33f41578eb48a6301d402180cb044e10440ae853085b70b6c28f4423844e10440e982a108450b6e16d82ab055a00642a5884c8a9b001c173454b8c4a043216dc2db0a3d14ee17584f685b70b6c15582ad0032032c29d8d2d1656098c00090ff16d914ee0658227082200640ae804304c614c681680e31e0617b400391ff075a416c15090430a3705c40e942e782961bd417d42db8032189403a8f0284ab09241d582a103a507ce00e83ac8033006412a4103825a07cc87691328033040c00c851b05b60b9a28ec1eb058d06b60e781c70359146e0818019067e47fc91a91ff00720eb41e580e320b6212c0f0817101f64004359450d876a0ecc57c440b833e065c0e940458816011216dc0cb04fa0b6a205c27d0815095612a850d1b61141e003814b0d160f6429c42a5a3fe48d212ac2a9054a095475a43bb828a074a16dcedb059509560b9825484a300dc30b825d084a1b6a086c27d0d61011602280b680330eec086851d0a0e006490882db052a0ab46ca8c4f04a10b6e2839211021a147400c8c351b6a0a646c4825185b646ec2fa85ed0d32094433a410d8a0e0434286810d0a3a141c6da82991b120f946d6851b087211a46d4451b8a0e04346da82991b120f9491d8dac821b141c594851d0ce2043487e851b052a3642086c5310219147628f85070776484428e8295055a36548dd85f505b60f946f0853301ca058c6ea92e32442109c6e2451d8a0e0eec9088db5053236248dd85f505b60f946d9851f0a3a03940b18daf25c648842138daa8a3b141c1dd92111b6a0a642998d88821b043414a82ab198505660ac815303a50eee28d82950a0e0eec87e8d908777141c1dd451b9b62141e081825521fa0aa41528eb484ab0a4c1528e2280331474154853b0a3e146c1f2850704aa040c87e82db2376039475381630bea3ab49108ea10916006455d453f8c32449a29ec1fd01d114ee28d81030a6700e49114531a24e484228fd2cd00ea2ca228dc51b0a3b141c6d8451b8a0e0a4c7114517830e02da283c3cd0a0d14361568ddc80330244144815d007201841878019061600b2283c507054a0a5415682ab1b0e369c87e8cc482072f1c08142618756074a07bc0f700590956283825b04aa09846bc82b11b65141e6cd829305520a9c7098e5b21fa33a2059c0bf09f202ca27dce711e3d13e61488f9c83b7296c1ae8a6a839307240ed80e889ef33b437b8ace82831c7c0a0425f84be29ba27acaef0789093e6d1824f1bcd13ce1cc828e89e305d4277c171005913b62ea85d3038a4572275c1f700be0cdc0e980c701be0c1c0d544df899a0702269c3c9026e074a268c37d0faa1c840c082670e99047e089811f031512f60fe80cb03a512ee140817521263d7a25cc1ff096b04e40ad44b183160b3202cc05900aa074a250c03d0ab5124e2588d92870f1f1c38b8f6d070d124604c81d2891b116c22c86970ad10ff63d7864502c6106a01ac03507f90f6e01a83da820300d40804451806a11420f0c03503c10af601a82bc872f00d41cb4489806a1bba1b8c03506e111e601a8738800700d40014473806a1aa21d8c0350761118601a86e8889700d45e44449806a334a1c4c0350711111e01a8bd4830f00d40c34445806a1b9a221c0350dc1108e01a8c04880b00d47f943ed806a30b21b3c0351f010d7e01a863a860700d418142f7806a4472174c03505ed09fe01a8f7c84b300d48014253806a23da128c0350e85077e01a82e883bb00d47ba40f3806a03ca0ecc0350f71074e01a81de839707dc8f8815a81df00d41f6841a806b108c01a847706cd00d60e58405196600d461391df0656074c0ee81d904a62fba01ac4051966143465480350846108465184df182e07740ec81cb03a614740778259188e185c6568c7f04fe108c2028cb30a1a32a428e80ef04b2311c30b80350842328c26f8c17195a31fc3c7844307ce17042df91b71922472465b835704a20d7c62944438846185c2028cb30b7616f44388f7a86bf07643d892ab004d09660ee81d90396074c1948bef065a094e1e68c7e806b108c0ee81d90396074c2218ca3086a10fc6488cb7193e183c2228ca9088e2b4428e865f10ba217c41087dd006a094c623832917de09647fa835f1329111e2028cb3184e14c460b80e5034602e2222c4050a1a32ca221c5bb0b82) (ReplayFast.packedGroup 6 0xefc8bb83c305320394050814b0dda0b443ae83850a7614c497d4385837e0d3c1e783238d3a154218bc00906460abe14c814f052e0abc161c0e501c642f2157c29901ca03ac00483bf22ee0a9e6c783ef0a610a6607581608513172c13f414f851200240a7826901ca018414b831b053209cc07280e300c20f14214853c8533083406f80e50072028414c83c900060a9a14cc51f01d64b8c072853b05d63324298841305323a02153c009078a0b9c1684289829e0184075800901220a241538384829f0a5c0a780eb235e09bc71382a9844e104406f80e300720abc8dd80910585053e072829700120c5c15483ef1b1e053c1e282730a63147c075866c829f03940a780e3014200241de82e705a20c3c1d184298f42176a168c0eb05a10b9e3b48dde855303ac004821101220a2411682a7877a2afa14bc0eb02c2147c598851f01d60b9c00486b30f124b8c3bf8791235e0aa403882a704c6189418d83bf21220a5c2b5853b0aa20c963478a48852f052c0ec834f0a76304414b8c56854f018413782270822052c0ec851f01d609bc12c824b0db20a9a173c51f01d60024359806100e2344c15483bf2122082a168c009074a0bac16882e68553002407582a90d661e4407287890efe147c97191cf00d20184038814b078641440b183250a760f242ac8530864b298c2ac8c6d18ea10a464142a980121acc3c880e50f1217643bf80610a3e01c468980eb25c629648e780a100d2052c1d283c306d60c94828822902c6156476190fb05a20bac0b68bb285270aa470e82931b4d0aa6154861e8ae71c74125453d86360e8c0ba81710709147e075851e8a57061c05d448d9f0a41821f7cd8f255a1b4c36a82931c8d0b9e5df8ae9177a44e45e042e583f206aa161c5f5084508fe0a587d703b1044e24688d481d703ac08982b9002e05ec45341f3803607ca089c0eb0572005c45380cb047e07f4161853d00e64b9417282e709a602641b4811307c50b9607588a701960f2c00482e50596080c25e815325950b9e0009005205a17ac8e182a6858703ac453823f0572005c004809105862afc1b442c38572005c0ca80b1055908fe07588a701960ae400b823f05960e4c101423f84ae03ac45380cb047e07e416180e900a2446400082e687271b1c36182e084bb097429542c3812208fc16180eb114e032c46380088587024407588a7047e02c415c801703f20f2c0658009032a074c15092f30bea22ea11fc0eb114e032c12b8009047e0b0c000859f07de1f442b992c917f60e4c15f83ed04a50e4e15c801707260b2a2b9c4d708763d943c788d487df03ac4538257058600042cf814b0406165c87c911905cf0e5497282e7054d0e5626b855a8727001c2b9423f81d6229c06582570572005c1e58009078a0a041c9823f0002167c07381d304fe44641ca82a100d600f42d1439580120cb40758257047e165c000859f00120f141c983cb114e039c13f9119072a204c2d1439581d6095c11f80010b3e00241e283930796229c073827f22320e5414082b9002e0fbc2d1c2a725c90fbe26b806b1eca0fba2cfc8a701962cac87f8b6d1eca2a245968b528b2f080c1bf88d3205a23621f7c8d507de00b211fc009078a0a0411f45918e420dbc082458d8fa20fb2124c2b9002e0f2c0ec82cb0aa2191c124458b800211022bfc259049107ce00881f28aef1c8c393821e8aeb1d9c10f45738de20bea075c0eb0ae30cb4004451185ee14422b5ce19052e33c22acc101083515463948725043d153e15c801707960a041c9854b8522074a152c533058d06ee1dc81770ad503ae0dd80eb054a152c01c92cb111d153634b81d88a9703ac01c826525a90a9612b8f4b02960a94075c0eb03750b6616c92be81d703ac03a91628377095c7a540eb84ae3d2c07581ba8a6335d45a741bb8572005c0bdc54d20b503ae07182570c1a0184065824d0572005c1e58009012206ec181822d01d60bdc298817b034e47e46058dbd05521bac6b98f7a8a63024403480ba8a0f0ae400b828305c1109634d82e087631d043a381d8854f2ffc15382ed9bb636ec2128dc285b71cb40ec428b85160b1a151c691043d095e7b180088417082c66882971b210066151884480130b6c0ae80190012095c00e801904ae0024173c3cb007a310c81691d7017a032c1208613097a17b40038f5f01320a3c0b883ac803b00f405e800707aa0b2c00e8fc685b7095c59442ad87960a4425e42958d860bec321828e84af00647ed829504ae153c14a82ad04ae1542157c1cd061e0ec214ac25705b60a542a542ab845a032404f429584ae0a5416d82aa84af0abc12b92cc855f0b9c2ac825700120064072850725c63234176842919920aba173c257259a03942ac8009239e0b9c2b88061003209a411186530a62052c00491cf0ae2058c62092208ae3234459a8eab084a3a6a2acc257259a03942ac82e7055a0a5412b80090032141c7238c8d08523324716450780c2057404891bb05121a6418785068ab303942ac45638082074a2acc25721fa00248e782e7052a006413483cd082514c61fe810518ca14e40b192208827385470d84291c2d0b9e12b800925c5095e00c80091992006400484130ab2057411182e716920b2c163809521b214c4270825716a515660ae822305ce2d24110919507a914c60ae80190446)))) (q (q (q (ReplayFast.packedGroup 6 0x436035801d0c460434095406b803a00fc2d3401f9822120463b401d80d60074095823f00d6007c04081b307262d220d9c06b23ae00ec12981b3010208fc00080072592007c10483590d450826104905b0bb6090413e8333060a104c2f0427d97f610941f6852f0faa1372129c06b0102032c11f833f04fa0b2c82d862d0d661644129423f80d606cc11f800708521a8a11fc081025609f4440401d807a475c00f801c836704ac11f870100d60204065823f06de135c0008b75259204242ee83ad03e62d2482d80e70076154c80285f5051e441c15988350faa3d940d988d50e0e16ba159c3cb09ba12a41598769076108fe26b800100d64b2400f8081047e1c2c57785dd04060dfc09581f320b645bc1a1824105ba17243e984dd0cc6104c55b82b2847f04ac26b800100d64b2404083cb06fe04242ee820320b60d1c1a2824106c208fc41a8f6511aa173c0ec869909e508fe964823f07320e5433144d789ae0dbc03586b315de04ac0408b4904a6416a26bc37f021204ac10181f30b7511761788b7c872b1a5c22e406b80d6173426b85df087e4b2c1ca45e18256156c82d45df8002229c2eec1090256176c82d44d78b9a01ac00388a70bba038426b8007021204ac214882b1ebd17762148b848bb743fc61d45cd914e001c03586b3021204ac13e8b490c5a1ac42f590050b2210a43f045b788d634aa035c32b00d617342db8327021204ac453905b1026135c7b2870111aa1c1c59d43958256229c1ca905a8b6f00042db84408b9b318c03545cb889a076223ccd3302fa35ba0f0caef08f101ae0de8001021204ac453820303e6416c1bf8241068a01ac1e485cb01ce135c1b08f650132198c0f0802c8b97346c2208f6b187517262a98ad503b116ee35983c90aa6095a209cfcd1fee14ba1acc3590825169e2b885a7021216ea2e2c5f50bda19e22e0d0ff1ec916fe6718078803b0074095425d8c6609721ccc5ed0e160a3c1cc823e8b7b0f94633442b8bee10aa2ddc3ad059d094e8028c650fa2094a2dbc10906de009c4538b49025516d66128fa2894f057c25345b385f60b2a12bc6210f02095a164d16f00a245b406582c88b4f0054806451f838a06a2169c36505a510061b5840088930234224429d853a294a1d7c15d075d10de21b851e87ab459c1ea42ef8b2e0bba25dc0cf097512f61e584bc83c7001c0f145a3886e34922cfc43b1661165e78280be84b3089c12c45778f8a1e72225c3cb0895112600d844888a302542284109800e04222bace631cea117c73e457180263da22b5c039232601e223acac31dce34dc23b8f1e885310a4584441f8ad611d420f456b9cf6117c7404559823e082a206c01308190e2e1a8838b0541152e2348e7681ff03fc0e9453f82ba032229ec7e123850e361c68d331e3611dc771453b84f21522298c3b920f5145629b82f70a2914ae007896c84e309c460c445da592007c1dc845c836f07bc3e781b685870b0c242451f8562121469241b786ca2dfc5ab8ba7171606dc5ce436181ce03840e9424f8aee0762123c3c901d2000c29540598c2607f402c84bd048d00be017824e84a74b24129875f23b90d661b0835915410ede57283b7175d0ea61d48b728a3b01040ee451b9ba62ea2283c115024600b227dcab5076e2a42267cb81076e2b72239c2f70a25116e0b8836886c70d8c1ac8b6488530d8c1b08ab286470eac1914413952e0d6c587425988220962144c0391dee0a2401643ef82ba06bc0d8803b07550eee0e6809f05410e9e1d5847286ab0f24150802d03a603fc1aa43a388be348a13fc27f0775003e761800f1d7e109c7724385807e34421bec3c5060a0e8a191c4f107890c6e2f585f70e210c5e148802d01e6056a154c3b305510bce22d8b5285d733e42388e9085872ff486f42a9874e0ed457940eb81d62b141ae8ab88527039c072815d0706444a12ac71f028903ae1ad83651795002607182c2800f001c93680eb00120954133861905261472152c2c702c10a4e004853f01d5082e0ea8a7a8013002400388a68167035c32a84e721fd0026149800901d6001c12a82a504160df41339275007202ca105c293001203ac1528673000e09541e5820a854b0a4c003814b04aa03ac13382a484ab001c0b042238f8e1cd4267400781d6088c00382551651001e075800705510a5604c828e84ab09f4316417b872e18b2003c2eb01960f2c11181bd01d600240bd81f9015e06540588255059648f4003829482f70bac11181bd007244ec0bd42558c7e016412a42eb84462ca2168c04103b10b0e06f80f304590abe1d187630ae9088e038822284af0e5c358422384ae088a154cfdb1e95088e11182938ae23d2a111c0eb04ce037c111923d1692378c0a586c70a0d088e07280e300ea03ac7ed829325c62edc11184c109f50a4e03a8a5901d609b47ed92291c7e46ec1b28292854f46ec6c7429981f208a417b42978f520c8a144c2910a35053e06f80e300720cdc057854a81d7053c0758b28816723bc059420b80720bcc6be8289119d053e0a78009065a3d2c8e6820a829f053c14c80e301ca2edc004832d1ec60a5c8d780eb0532039413782a9054d0a5e1bc814e84470bac967414f80120cb40a782971e95053e075814f00e205820a7c317235e0a640a78061052e002415782630636088c16180eb0012) (ReplayFast.packedGroup 6 0x1c403383c50256112e0fe84d30a9e112a295c40f0a550d361a683510c8e41ba02ac37d00aa0f2409b83610ad1015602a85698a7207f45cb405580e601c4033837d03fa13742498597097a112c86c8291013a0152249c07102550df60e6853903fa45c219fc493067e3cfc1be453986da01c40a9853902ba01c40a9856582ea116a175c2eb132d120e2418d0f1a7a11f469c448389063bb423f8f308907120c2408ee885bb1ea43d082dc876f13940ad43b5856604aa1d9c3b7076a0ecc58545618082053a2a9c04106c10a3e8a88ff7051e1d942b2449396423cfc58940ff892603fc5d24539897a04aa22dc219059301c48b69005059212f42fa829482eb05d422d42db8a72319416d454980e6189c8bf430b974a2eac558912116c503b608488a700de09940b0854905960f540e7830b01d9140601185010a75068608481a102c1154611a90d88413055c00e406380c60822277c0410885128e3d78f5e84970964125446589462c14583857b1605018e031846481b3063406c812683132ccc0c444a38b12128a212c5970b6510062cb840084af04f412b43c786d613ba07bc21301ed0a8e10882a2836f170c0db4289878e0a2214cc0290531108e1088424855701a415540038792000a1a2c20f08450b6e61c8bbb0fae0b6a186c30d068912fe5368bac893f127c6cc8a67097e2e1a2a6cae305ea29322a4c109051605822a1c6910fe642420e9c54303a5151e86c8160854b0424152452794ce0bd45d2451f9ebe0582265cc6107c9132626584c7099229a2265ca6709962e92279c7a309e5128e2c98548883b222425186c508390156763852f00a913b61e0852709d90f062a285470f460f02262c4c50a3d002e0058e948a1b00543f743b980820bda189c3790a1904b638a812d0ccd05de0bb83b881ab03541e784a285df01d4039801c858b463c02bcfcd00ad034e17783130589015e02b8bfd0bd6034a2a5c529230d15262be8c02858b062c162451f9e76132c2638a7c874f048c1d34519a1b22d2427042459f9a302c29741898312131c419410d821a41e2080c5850a32040202bcfcd17fa0bbc02b82c48353073c0e381a88487062c7af40558b72090c12280550951035606880d488c303ec230451b8cfe1382237c56108dd066e0cd819303a5119676784651a1d04062c28100849f04e42a487a3049d14662bc858f1605143e0088cfa849f1ea43d7824e8a1b0dec00e44f38f521ebc3d9824e859b43fc76382cc89df0db400e44d78172048c0cc8516857b067c0cb82bc899f005401191c701790ee61dc856c872b48ac1ca44918a360ed41d98b0688ab11540164095812a1242173c2e707ca22fa1ddc3b3077512be28684ce86b31c741ac446f8932074a215c9ab156910a6548841f86b62b6a20bcc7b14850eee1da8a9487474154552439d9d263a8c2348eac869f0d3c1a6855103aa1a3c1dd439387260e7423f84811d150e7667b847d19e50e669508aa8872b0e641ca847d0a950e667348e8b08ce39ea1cace6508da397a05ac18701690e4e7348e65090633aa079c41f1cd22e0c73040d981b203ca1bfc78b0d650d8e1b18b2486fb196c5d5436fa0621f4c359435397fa0d4a0eec21103ba0b821a9c485082e47cc3228352859b1b2416643598e3e1072166c0d705990d562a8834e83bb1a5434c81dc869303ec18a4345873a0e7c14084ee83e735746b685191add059e7fb8f60808b011420e410182ce2bfa031c477074501163b58100806b073428f401d806a00740f98ef6806b01040de801d06920d640318045068a1d2400e80350cd20b841aa8045068a0e241afc02704310d5601c802d0a8204aa1a2c01d068a0d26071856a868b00740228349006a143c215861b1fd20d1201ac1cf01be00d21a4c3cb02550d162d9812a808b0d64022821886071c841aa4219825606760848b4882e30ee42b4413b824e043602080f2809306740ca81d2808b011400e803900a201e406f80e301ca45bc02492cb1fde04348b682c9200a08648ff85f501f60a3c0b8839f003a00e41de8680821b01140288049259645bc7f7810d0fa2007401c807901ca037c09d8441165a038c1078003071200b40478091030e0df41a488750665012600e803900a201e407280450276110406f80e3041e0dbc8b682c9200a0c0c04885f5005a0a3c0b880bb077a012209dc0df01c60394028916f00723b1c2dc835f068a04ec965821886bf16e4107818703a630a40164045808a080a123c3c901f643a2022c007003a0d6406f80e300c60d7c21d8039165a04ac084842923fe01141238f450b6a2c7a123c1bd048e0dfa14bc7af052d0c0e06f80e307960c0c159435f803a0d7c072858a81ff12bc5c440fb81f603fa1c2c1e10d650dbe1078247868a091a1afc35f003a15c491b435f803a00e42df43598ad600721a3c7d5171d0d0e3af835e85cb05bc2cd82e4867f2c4c5bf865916f90b7631083970eee1aba159c2c9247909f6349854c84af142457342538c9e172a11fc109047d090601f8d6884133b642db8f0883bf46dc8c486c502c504361f6857e80d705740ef402b84ae1aca00ec06b003a00fc08682090876475c015812a84130434035801d070a0424104823fa0b604aa086c01d021a44640f9c12b021207ca104c5c107c904360868a768367349c783846f1e35)) (q (ReplayFast.packedGroup 6 0x24c012826704da38fc316800703e20d540798a57063a2a0c1e6839c83e3015453780f282cb015400e806904e602ea064c055003a099c06484091691032606482ef237600cc71f40c985de00cc33e833b0192008c71f82011fce0a32064c069019208b40488b2a806305947668ee680273eec01883e7012611d400d8013003a10fc02a807c82cb11fc23e8d3680633eec1f38093013a006c04281fd08ea080c0f8803109023c04126800704d6099c6ee8e0f0d960592101c63d086608aa0f8c09d012607f469b824d010a345413381f10c6e33620fece45090233820f8c00709021a1c0388cd883c3099410441bd8b2a13f41ef85d70f52341a0c8c21f0686410a031c19104ca151c1bb8d7d18aa13141bc836b03060d5c0038a5d150a0c2c32b806283230ddc1bc836b0306099435981910fa607842e941918d5a312439685470f5e1acc6248d7d0a1a315491088b10fa62f8c24483c083070f1c6248c3f01da06062a384e082ff0ddc4534111899a291207fc00701fd036e06d811082eb05d40c1847882eb354c67e817f1d6104ae06690d90255059e00382d51749053e56e84cd15c504ae04890c682232df42638b7a81df34ac19f8f2281b713042618ba480b7016c0a240c380aa4452060cb5705be2eaa056c4db178902665ac82df1759022e003822e80e7001c02a808280e30aec025882680bf001c1024059800e04245c88b4903e1015602a80710822089c10c40558116046c05680730116016405780b100aa13e4038833480b301540fe807100b201cc19a805f015a03a404581fd03aa031c033c30702b501660388055011601cc19a80e1066e0d840a9812a80ab022c02a807100e602b402c80e5029e4324107820d05210166056807300e2019c02f808b00aa07f402c80c102a2044404c83ef09d606442fd820f0be608348f380ef07e214aa060c1fd00b202b41db40598116046c07080ad00e2019c02f808b00aa07f41d780c3220e0f0c0608337108e059c6408071094203840fe8847095602b4039806700be01540038001043208fc02c864706361d347f787d5225609ec06d886d04b60bb206dc00708b90306108820d01820b32061c055221502b604580ad02ba053a056c15302ae022c0fe836d06f6441c03882c90405026629f819a8117010406180cb013207f4033805f0572005c056815701160c5a056c099018602b406582b9002e01c4039867d03fa019c02f844f01b606f418b40db815a01c4039867d03fa113c06182b9002e17140a984bd02ea0a5415940c381b605440618073015a01c419a8067013207f40b383690192092206dc0c3015a0ac403980710cfa060419a81fd02b604cc06d80c303fa056c0ea809901d1030e06180ac82cf04cc29040ad83fa026402f80ad0196019c0b382b9002e0c5c039823302a2092622480e8846702b40fe809900be032c03381670572005c18b807107c606f606582b301d2150414090428117022c1b340ad80e601548648071013202b4127416780e601c404c805502a608cc1b684930572032c25e801702ea059c0de90c9001d08ce0a9836d049e0ae406584bd002e05d412480990466093e038807305ad09261648de2837b01cc91085eb00e646dc910849b0bea17dc144824e818701cc5f34099808207f41a6805f00ce01c403980e10132030a095c07100e607f402f806701330cd418b8219047e18fc04c805881870384038834d03fa0d8c09580c306be134a095c0e102560d9c1a6807100ce017c0fe81bd062e02641da412b869a01c4070836303fa056c09981cd00ce04ac1248597055a12ec5e74249869a01c407081fd02b60734033805f0256112c2cb82ad0a820f1427a870b0f0a1dec124436380e2019c0fe80bd0bd60d8c0ad83e325e608621b1c1fd00e2019c02f820d062e0d9c1afc099047d0d361bb815306c2054c1b681bd0ac900162848004867f11c478443358bf617cc33c42cd841e0834207895e82cf059c166428980aa07f41c0847284f72c5c58e8b1916222c6c0fa8fdc845f2b64571420583e22e4202ec20f00ba00b2090c61909ba3eec0f584a8823b2e9432b8ba680ab015408e812100e2019c10280af037a13e2102c12100aa04740fe83b700e607f402a811d024212d4172827b0b421374249813781ba0912090c055024205742b0412182a6015408e854903fa0b94090920f039203a482e91e7018e169435988c4824301540a980e106e201c41b6845a80ab07f402a8121079204dc0c3805f00ce01c403980df040a19f4117820d005a0a2407d84cf06520d44251834c840b04dc1e48375040a0c5a117c05501be048409b81fd0792061c1b680c380ce017c1e481fd062e083c038833503fa051c123840f01860da2090c07106be0484117805501be01cc038805f02ba07f40a9833f01220a241649204867f0154038854901ca02b4039807105660b5a16dc7751dc90a46056840f12d908be02a807103fa056c09981bd01b701c41b48091076902b6000800e80ab14e40fe852d0a7207f40568055045e14e40fe81210e0e056c0eb82da80ab14e40fe8055015b04dc8b8405580e21284039807100ce01540ae85390a9207f406d800702421c1c0ad867d067e0d8c148860d1b4a33d46a78e59010a02b2117c22f0d650b6e310870d05b5015602a80e10ad101561be8055045e) (ReplayFast.packedGroup 6 0x4f6002813c833b05b45b1418b8e0a1c1c1fb4187919e00e41bb807c82f7098c064816082ef00e491540478a6a011a0bac05101f1059603b8055114d037606e852e829f074c0ec414d89e23fe20a3c1d50072145a0a1c407057a02e20a0c265003904f602a80f8825f014c218807a80ff18442168b0c80fb01f402a807e825715641654121800e1b545be410d84320b3a080ce631f323a2207cc26f003903c602a8383003903560d88175002d034e25987050735032631280c903d60a2a064c0c90442229a064c625224e034a062c6250b2e3f4c02186b3018a212c34880910ebe0efc06482fd016d032611b8239061a087a062c0430c4a291c8ca81eb048502861f68254813f017c0858072813713842ea4083844e436200bc017152201542a6404b80da062a00bc0170a99008e041858c802f005c5708023029e2b8c178804b15a5020e3ac875b07a61642025c01715c22b8c3e5810901162d2411a8adb083e219a011cae305e2008a022c7d507da0f2440984d9094a176468d855f20c201144f583910111005e00b808a804b1c8409240178a9a2b8c00b82f115a5005e0f6801715be04bc0a38109169208d41138adb085243b48a34017804a005c572804b149a022c3fb87d52082108438f8109079607640ce8bfd131e151409e84450aba14a4289404b85ea2b8a00bc017004b2b7457182f505e22934011c07515a5005e571865715c61f14084808b05ea0bc45268ad31692089c11a88ed15b5004e02a801c800b015400e82ef00d2004c33783f500aa0074009866f0cd6001400b91810d1e027c1ec401780aa00741338025002e0bbc26e90d901ca001413585bd00c2080c02580e701c2004c034826d01060f24078808906060e24229809b00460f4a035c02905be3142002c06b00aa00741338025002e0bbc26e90d900960394135826d0c9a0014633810902ce01cc051827503de0fec21b882f005100163598005004a005c17780e100261f443168121082a0e5a04fc66f0189001602a801d002619bc06286b3004a005c17784dd0f6e09d42d180e100d603940e8809f00aa007464181d700260aac17f80a1000a16a408082708143004c00b80e500aa00740308bdb01f22b9a035c055003a005c07280130cde19ac108806b1906466c05082a30d220f6461c40a18a4a09dc609406b80aa0074009866b03b9012e00b80e500aa0074009866b04da012c0ee8c831822466c2358c6a8097005c0728055003a0184135826d049a01ac2088c83182230cc62b82bb08d60a74635804b040631a2035c01700aa007413680e50d461acc00b80a100aa007413680130cd619bc07080e5004a0bbc035841502421a8a035c0c90fda125c03540c98fa205ea050c017004a0bbc26e402381ce038402a801d002619bc3358faf06121c0c13f401780aa0074009826b002e008a014c0551b422d8a011c1c90cd61cfc3a2802305c209f41cb8b52804719bc06440178026035407180df00aa1c1c08680130e0e1bd438080d501c6037c0508023249e015400e866f0cd60094030826b0452005c17b85110a26263c0e6815d079e14c200bc055003a09ac050822901be004c33787070e8a1cfc06a80e3004619ac012806100d209b41778017005203ec170833304fa05dc2d581890ca1005e1778055003a004c335802302820354337802500c2005c10983cf0255005e02a801d04d60284114801304ce1c1c38080d501c60094030806904da02240a28187002e00b2095c70100aa0074030806905de084c0bb85ad08ca062478d40f385de062206ac0130e8a1cfc01182ef004a062406f80af01c6028402a801d0cde19ac135826d01e608b408a822901f6094c19981a70ca1008e02a801d002619bc030826b00d2033406a80a101c61cfc095802300520a6429d85a30dea129a095c01301aa015400e812b045a100c647412b8026015400e866f04d603ca00bc017042216c4350801716020b7c51940f38c0208443588e270299035602a801d0026072406a80290e7e1d140798163088609f41e940f38052100a06ac055003a09ac009866b0cde032411681b505c1032630086b1002e08446338142803f017c039810b0115004e02a801d04ce067400982ef1c7e18b421e802500aa0074133826b003e024c0c48e2707ca04ac5a94093854e2a2200fc2ef1c7e015400e826d087a18b40098475151a038c06f805505de009419d801d04ce0184034826d02ce01cc5378485048e10dc06a81b6802701541778025000e042400e826709ba436407380e5095638fc316843d067609b4326816700e6007c0f780310ade171c457886b012629bc52b81bf086e10bc116801304e9024e25581ef0ade171c45787ff0fda4494094846e804b015400e826d05de0094072843d012638fc3168007019200c6018910c819313642e780551c7e18b400f86630536186c223401f8792320c537801e8127024c0128055003a19bc89384d91eca10f407286628127015400e866f0cd6009426c843d01ca09b413382ef247a001c04984d90faa146c1bf866281271f547dd844d044a0fb4351808380aa024c1ad8082812719945b140718c6e01c2012c033004a2cac063843d0192015400e826d04ce0184135806905de38fc19d802d037e031c91e8055119218b412f80f2804b00cc30d816500aa007417781e5087a))) (q (q (ReplayFast.packedGroup 6 0x165408640f187ae2d5a074c00502c1035e21c861d22fd035653c84c3095a2fb45f88ac7090e2fca066c1f907d5031e00486b2818b0dbc35987d30f16175c0b981c7051502de3c082d080432ab40108aaa816305cc82d4095865a035202dc155012901260d3821c80870bd447d4035869609ba004c049001200d43c5878d00860cc40d880c502c1010e02d80b10086002414540b180b600d43c6878b001207540eb81ac80b7002401a878b0f1a3cf402d828a810709bc028824a80b700d43c6878b03620c8401a86210f1a1ddc3c08009017e29942a1805b05a21be417d405b8d2218843d786df02b20a8a021c0350c421e0400480bf21fa212c3488a650dca0a8c0c88239194900d6386805b021200241e190a3006a0dac8698160806b00d4380800701060f0c02d800914de02dc021832b035a02c46f1816081630994021c701000e00d453780b70162020c02d83c30df2002406380430729031e53780c702460e52063c333232a0c5205bc0b100b6299418c81008163020c3858f348107016c1e190a30e161c0401a81b11e86001c195832102460d4453783f90725016e004805b04820584041866280b700243bc8035021216743c19195016205840cb819f01ae09142a88277029e016a058c70b0012465420381090f061de416884ef0b3a00d405f8fd10a66429c14b869d04b213cc11f8134806b0f0c0b4811b01621e3c01a81a9049102c601c8009016e0234911828a812703dc1c540838b3a472c7e6821a809f013c8754049914e002600480e5078607e40ae8093009200242d2910a8093012404181a502ba064c00484ab00aa416400e80610aa604a428380b10ade041c0b3807303de0c42058ca47097605cc7fb8662812703c40d7408383f2015400e806107860fba024c1f900aa0074034806107860eba004c04903f2002407480c7019a020c2ce84591515020e0fc8009010603a2024c1f9001203a4009806905de0124041c3c31e7901262d283f28013037c02480af03f2004c0ae822d01f6299403080b1000600249028265205a0f0c199404983f2004c03082ef009202bc058815d04a610641c18009000a0f0c60e85a507e6003c10740498106015482c80cd002601d4002814301fe012430085f3041a165c8d781290d620d5c04989250c162672041c1f920b2020c079801300ea27b407fc143032a069c03080cd015e02c40fc822d04a60ee420e8f6701fd050e03080cd015e02c40fc815d00120e0c1298c1d083a167407fcfbf030a17d48c440f3a0b203fa041c0e9019a03ca00cca4300321ffc0874019915e07042e18a6902c2127c0418018826f34ac3688d2c826b05140a14133891a0b1208cc61b03d63124139851d195d04360de87a30f42093a04dcc4304c6004a033c6d104a1013621f84e6803707c4791400182ca01540fb800100360ddc026837b06da019c0ab85a120b20c9c20681a9063630fc843810c80cf006c0a9815703ee01541b88147220d013601c819704b5006e0fb8207003601540b0401b8002006c04d81f700ce056c0998055017e00b4026811923fe1e949594119809a0154270804d0002166410d809b00aa02fc0fb801b00ce056c1c7821120b21acc61d409b80aa01b4453404d800201542cc8231026e058200dc055017e004400d8135033613e2000c055017e000402680110036091a026c1f700aa026c000804d017e019c0ad81cb026600e401680d181220a2a033c055017e04640a88220809b07dc02a80bf03aa01340688066800307dc02a81570002073c0268187035500060ab8c0903ee015404d8c5f04224164020816f000212547a0915f0bda17f413487108493015405f806d00ca0882000c153181207dc2eb87a500aa026c254824900da0002108d0c904224412124c055017e1274029822082ff01540bf4231823612e202cc059000e2e441788b1680b3017c0038059046a2d74113805515522e441778b7704622e4c1bc82ef0212416c02c800700aa2aa41138b91046a2d745bb8231172609240b9870916ba0d6c554425984b2092c10f82fb0d390a2e084851e82b308e411f404180820562144c041069109fe0208cdc829f01040a741438082050a0a3c041028d0646020819080c7010403140d9808203620e6c0410399066e020819a84fb0104230427b808211ba13bc0410815077602081dc81f7010407d427380820b72024c041009109c6020838480570104015426980821452130c041062d097e02083b084b70104202425580820ba2129c04105c5093e87a84fd164d092602082bf07b5091e08d84f884872acc32b8ab0847f2fdc212422b855208aa119c055114e2f840b042138fee084a117d14710862004833410f83da043a115c3a9002d08a60048012844b1be4385821e812b010404a8316844301040fb826084330104036831680970b2c0df804a84270dcc16142118c4e470a107c10914ba416c0514209803e3532102c657014502d602080b4840709a400e805504d2229a03cc2ef00f1080600988a683fb0bbc03e41f19e2611c469a81df9e2611a477291851e2611b479540c38186015488b41d98526004a004c041001105360ae814c83af010426b4015802a14020e9c2ef03bd04be01f812e83a300148f741cd82360e9a0e4c3bb09f506de100859517a5028e00380a2836b1f543a683470ae5) (ReplayFast.packedGroup 6 0x22bc44983cd21c2035c3a7875509d22dbc291848f003d035e81988ad1196438410b8755173e2dbc18282e681a32e442c080d101830d5c06040d19756034406ac0c302c20d9403940d180b22eac10080c306ca0d745588b630ab20682061c0c10186162400b40c38012161c5d640c1a06622bc3ff800d04020ddc1b58ab1021e2d8a057c365001902360ae808d015e08a2046c11502ba063c0cc8255011a0342058c3330dca0a2204ec073013902ae34880c2814301cc44f404d800a013204fc8130425023e17780c080e701640394071849a0802035c50f01b1010605082d080670164035402d80b2027a00dc3a108b1005601c90510172010406b8039000a0bbc03080e50066074c1fe8071239e0fcc7b9801b0bd617cc9108015005a001c0f280da80e3010407280050162023c00380e500aa1acc85f806280670394002804101ae00cc038808f02e602ac058c8911ccd02ae1778265247a028a047c01b03be3c5c22f8eec80e303943c982ef000a473c00d818920521e9405181df16920994746403381ca1e4c177800500aa00e403891cf07e6006c0c490bf006613b406a407181ca001400740418c9a01c4047804101ca003c0208071011e039421080ab02c648846248007150621fa055c0d7008208543268071011e039407180ab0626052a055c0610842298c13781d317fa058c7b080ab02d50106047842100720102047c0b905de021602c80a280e301c404280b905de001c3688b7c808343dc8c5807b011a023c020800c810b10848b1407180e210c47b985eb0be6488404280b1001901c603880b905de03943c991cf1e020bbc8e780e501da109c78f40ed80720bbc1f991cf01ca3c7c17780550312122c53c8033217e13b45608bdd17be121c5eb407180e202e417791cf1e2902c687b812f011a023c020407180e202c487b812f011a023c0208e74816310c47b985eb244217cc042c0e502c602c40a54071807244ec06b8039017202ec17780e51c721e4c042829f00e21b3c5418b7c80e309347398e351dde099434380711bfd035e00980b881871a6c5a94099800e026200cc01902c1013e0a8804e81631b0436283d1219100860038bab150a008494b401980b2080400c837915090066003805900ea0d5c100837706d60274052801900b2001c0819137044e436424f40a5800e035c52d409d800e49c45584075800e149a02cc0210e0204241008055014a001c5378b4902820032017c007005329bc006402180aa04245a48141040200840038029014a0b040064029804204245a48201014a02c402a8007000a0bbc0a08aa5048629bc0618e8c80431c1c02a8201000e00a40178aaf03ea2ac455a809d02122d24113905b0162165c02c85830186313445688cb03ce2a8c1408021000a01a417790c9061e09e455285530371008602a8007156a030c5578583156207d462688ad1196079c55188af10822264555802102621c641ff81790ed20d0427482f9051e0e7c1de85b0805f001c1008029005e016402a8075154a042405880c307d24324773402f8faa01548a781b710d2005c0e4802e80531c1c01440cb850a0b82014c20102122d2411c905b014a02c40148055000e0014177814116fa0e8c7a280e50a7a108c3f6402980b208040848b490472416c0588007084200a406d83e921923b5486480e50846198a014c421219208041bc805907d2080404e8109169208e4113905b014a02c400381dd17860b6c0148b9b03da08ba04ec0070212080405282ef16b6001404e8b6516c602c438380592192227204ec007021208040528b630f8a0154550905b01962d24058859706ca07b40028069028203b47a286d101ca039c7b88cf516be11c473c8ff7013a0c3c13c856281db001c5b18055000a0bbc0a08b5b0cae3a3206bc2f516c5031e00384be8183015400e80611a2502f67b2869b04f502de313807c8153001c264407d85de45fa03cc07900f9029e01e901500a2098c0fe40678eee02da031c3c70626018c03382ef154a2dec5ad8b7f03d22df2033c06301da2972031c42103a2019c0408d7d246a018a033c313078e1a7c1ab817300ce0e940a0923d0182029c32b819d0485019e0b983c7062600740a0923d00c201a4003817308421a7c1ab80c1014e031c03340a7814e02a455782d316c102a6266857709bd029e5d28ab1070e2d8a033c017023a090c66580c10cae2eb41858b63029a019c0b64095814e02a400b40679496044453a402f80aa2ac419c8aa6801b1f8407f91c30fc200bc1808da301fe398c0068e87012a3a240338e6d086a0ad47c540958fc2398c1bf8e8508ce03ea017c0ff012a04f46d18de7005e080413780d70202398a04ac7e1007a02f4083817b01fe041c2cf8109000e3f6c74382ef01ca2d240b9850b16962d54436865716ae105413883310129041e74480ff0a7a398c086803d01fe03949158f8a81ff03fc0838e6281ff1f848bf8007023603fc2648e7c8237031474480ff1cfa118c08681771ce9041e1f380ff1cfa15d423b817719e103fe17780ff1d0e39f43f08107024104367448cf10fc211ec35191c31cf9041e083917f1cc5041e73e8f8301ff03fc21e8e6281ff001407f8de7040209341358da30203078c40a882102c2379c15c90d910f2493c73640ff84ce080207dcc150d6103de133801c81e7)) (q (ReplayFast.packedGroup 6 0xd6446a80270e9900ce05f898f190200cc382804902e2091201ac00309c100ce4938043113e042c0f9402f803a000c03d80510102003c015c31304dd003e01e8003005601ec029808104d60174019802f001d00ce001809b030100c600181608057080c001809b000e0424011812b192500862d1906104dd002e00584e680070bbc001401f817e013c01d805a803701b40ff806504c1005625586b3015203145f19068802705d466a4005801e110402e400380b2001c011800b0006004c002805500ba006c00a8027011e050409b92ad06f200d400f88150cae20a47918e0501de08ec1f28e3c803f001c94b401580ba000c00a801b800e008c26684b702ce20d400d401580aa001c011800b002601a4002805d002a003c006818b009500560068055000e008c0058005002a48841a9864514de041463286ec802b005402a80070046002c001920f09ca09fc6b5801f0e0e012a00ac055000e008c005800500ba011c1f3800f001a1bb402584150055000e0ae80550142001c0118201001601740348061000a037c00a80090d66000c01884c30d4a3c8c32b802106f200cc7a24015800a080403080690212002c02e80bb191e00545988c490836003a00ac00700460174261800502ba08040308abf079e011400a800b00d201547a28f0b0096062c4288b42802b002c1ab8027011e00546ea405d810a2972026c18d0125011e0238ed4805b001c01640359f0e474c791403180b20262017c62b00fa058421e862b0602001c064802d8dda008a00dc00709fd002e009806100d20394073800500aa006c013832702820cac00383af0046002c38682fd0061002e009806900360cac07380e500c20c9c1d78027000e02dc005802c80370bbc0028055003600bc01a80b70016001c011800d0732227452b402d802e03940164035805e004c07280e7001201a407080550e1a04ec17783f3000e005c016c02d0e7900c600f83dc805f004c030806901c2039c00281730d662bbc3c68781029a019c017831f006a09f2017c0e70d660024009806901c20154386813b02e6291c310801b000a46bc0728b95014e0d3c003804c80371c04359870700b2017c17780a30e0202640038023016e1552005c0b70e1e1c1c005854b01ca0bbc0028483000e016401182050041002e01781d901ca0bbc38380b7000a017403184d9001608ac01886630b2a006a031c2ef02ba004c07284ab000a0154031822b0766124425781c9061e1f245ff855300b2022c094817d05b1018e17780050017002c042405d805e076417780b700260184072805d09b202b48db85f501e6115c331405d89ba125402e88bf04560baa02ec5ad11a900be37d87070e1e004c030806901ca038407382ef000a0154193831d065a0cbc8d780f900ba033417283830b4213743eb815f005e04cc3249061029e2fec228821e805f1bec0098005064e46bc387815f00aa0cb407c806901c2039c0178275048a087c229834480bb0014193832d002646bc18e86fb0e1e017403985cf005e018c10f402f800a0c9c02a832d01f2004c383802e80e700141938055065a03e4009831d0df61c1c3878073005f08f40174073800a004c8d7821f0fae018a02ec005064e015419680f9002646bc197831d0df61c3c05b806100d2038407380731f0a08f410f853700ba09a2039c3270e0e02dc07282ef000a01541c980eb09ee120c32b802080c7004c00291af00c201a41e28323055e1d9c2a98283050e0a84041405d8376141422a404d80aa29bc104404984724362013c02700320bbc02a80271662001c03140278c421acc3e9885b0306449c14586b30fa642da00ec005009a009c21f805d003a09ac13686730ce202e482c910523ee068c024401d803a013402e80730072009c21f800500024ac487b8f9f0f4a024425882ce80e700e4002863f00a2099c03c800103fe184c05a405d804e10fc0438072804f0424043843d000a009c07b8d7d246a027c270816100ba0b1a04fc005004e03dc2a34027809a009c00280010172021c21e80e90a320b1c86c8c3a804f009c5f58d7a810f01340628118809b013401c80050402099c2b3404d809a10f4043837f0719021e21e804d08e901ce21e84748087010c07e4045808a07c202ec0ab05e5006e14d801a808b1b44022404b800e0b7c0784045800e008e0118bab00ba08041b58045015e2ac2022c20106d6042402a81a102c2033c11a806d037e0eb2011c05d00962e941008109134613441b987211562434c092813f03da2d540b08b7d013e2e6c0118707008a2e445c48a8302910176100805d06f2012c5d2807320b2005c02e8b6304022eac3e4837715621c3419e8b9080e701740bf8ab103da2eb43e1835716c608041bc812d175501765b1804b174a080408489a300ba2ac403981ff02c200341ae8bab0256156411b82390516032c10c405d96c6015e1ad800c8097012c02b8baa80970804061805d02120d9406a835d15622d8c11a804a80bb0d5c06140578e0e08045c8858101a2030408480d700aa05941198a6902c22df45b19149115e22ac44c88a1016604e40438c7300ae1564095870109d22eb4124801720ea155c5b78b9f0502095c036805c81672df42e18b9b20ee02cc5c440d79562268c084820101a2030c1ad8b6300462eb45c8858101821c8486981612066) (ReplayFast.packedGroup 5 0x3a000c0038023001e4a1c000800510ea001400e803b001a0784189801f0022004c004800b022a010a005c003003e001c00c84d50066002a004c0030011004e002800d03c200ec08b804280230044006c01d0402003401280050402007401f805100960034001800700761c1c38092cb1fde0cbc1908013009e00e41cf802d086a00540248bc3003607ec04b8044802b00ac20980308027008c001802f024e013407a804108560e7c04a86a504563402005c1270fe2063402380f50ba2044a002c005004e0804132800b002601bc21d801900a6135401e855a80270014008c00706260f1c011805d002a00d402c865705a5002e00280070046009c00e86ec80132d4c2658052800b0014004843b000600740164009800200142108071003a00340018015000e00b421a800b0a0600dc011820107ba042c00b8009004a015439786a51e020974797400b800e3b946ae8ebf05b601fa002c001000a007410a8012800b000400e821500160804003800500621004014400580222f0c10080210009002e00e800a809b1c84478804c808704241ea803080670804011801708021f3401a8033002a0cf402c403f84de003e007862906520c7c180803f006a022400a805700b100fe39784a100ee3f6c194800d004b001c53784010061007e046802e80370dcc0124015813a00061008377002a00d4100803100c6100408485591ebe04ac11b8165003e00fc000805d002a001c011805900b6195c38a8042800301842ac800103fe006c14083c50161010e1118043001900fe0b2805d040200c4084812b047215647af801500c610040038009002e008c01a80590cae1c5402f870d050a00cc00d901f00b5005610081090062018c0b280150017000c003800b0045005600a82390ab200fc7af82850035002e00586ec80c7018c105811f0061018e10080310212099c165406180ee003a001c6b3001200bc001837f0c420c9435840038d66002400183e10b3e00bc1bf81b2802b003c13740038006005200fc003003d004e00180128037057400d405f82ba089200cc0030031016e001807480b3000c05240558006031a029c0030549013e0ae85068097000c875404982ba034a023c00300d501160ae81cc8087000c0ed40418006105a01fc15d05c100f60019222807305741d5403580062a12019c00314c100be00180b88057000c2714011803a1c1c0088313259500460178011000602043ea850d1afa003c01a803317a600e40158141036a2f0c06e403989320adc02083ed04be02f47af8082806700d4017803f007200ec00880030a1a02040fd85d1038a070c3ea8033092a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30573 : (runProg 6 (evenMask 217) (s30573,get4 s30573 0) p30573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z4634,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1772,(R Z5861 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2536 113),Z7371,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u68 Z192 68),Z3684,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1063,Z4879,Z1063,Z1063⟩,⟨(R u38 Z1943 38),Z6522,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2700,Z7671,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1259 u26 26),Z5177,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2113,Z6990,Z2113,Z2113⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z7789 u44 44) u108 108),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z690,Z4248,Z690,Z690⟩,⟨Z1447,(R Z5381 u86 86),Z1447,Z1447⟩,⟨(R u38 Z2359 38),(R (R Z7183 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u122 Z3214 122)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z904 90),(R Z4682 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7437,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1085,(R Z4939 u86 86),Z1085,Z1085⟩,⟨Z2024,(R (R Z6634 u44 44) u108 108),Z2024,Z2024⟩,⟨(R u38 Z2756 38),Z7703,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u90 Z501 90),Z4054,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5206 u86 86),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R (R Z2157 u44 44) u58 58),Z7012,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u127 Z3051 127),Z7828,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z714,(R (R Z4301 u86 86) u120 120),Z714,Z714⟩,⟨Z1497,(R Z5410 u86 86),Z1497,Z1497⟩,⟨Z2387,Z7231,Z2387,Z2387⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z4732,Z961,Z961⟩,⟨(R Z1865 u108 108),Z6210,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2632 113),(R (R Z7479 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z5013,Z1171,Z1171⟩,⟨(R u38 Z2041 38),Z6901,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2846 127),Z7737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4128 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1367 u31 31),(R Z5307 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2230,Z7049,Z2230,Z2230⟩,(R u122 Z3101 122)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4368,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1536,(R Z5506 u120 120),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3639,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z988 24),(R Z4792 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1926 38),(R (R Z6430 u44 44) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2669,Z7645,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z386 68),Z3863,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u24 Z1192 24),(R Z5084 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6941 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7757,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4191 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 Z1411 32),(R Z5348 u86 86),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2330,Z7135,Z2330,Z2330⟩,(R u127 Z3162 127)⟩,⟨⟨Z758,(R Z4502 u120 120),Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5771 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z7290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,(R Z5870 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2540 113),(R (R Z7383 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3703,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4895 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6558,Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R (R Z7680 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,⟨(R u90 Z1265 90),(R Z5190 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2122,Z6995,Z2122,Z2122⟩,⟨(R u122 Z3008 122),Z7800,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z695,(R Z4264 u86 86),Z695,Z695⟩,⟨(R Z1468 u31 31),(R (R Z5394 u86 86) u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2363 38),Z7191,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3218⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4696,Z922,Z922⟩,⟨Z1830,Z6154,Z1830,Z1830⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z7448 u44 44) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u38 Z263 38),Z3756,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1089 24),(R Z4945 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2029,(R (R Z6656 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u38 Z2773 38),(R (R Z7713 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z512,(R Z4060 u86 86),Z512,Z512⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5219 u120 120),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R u122 Z2168 122),Z7018,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3062 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z718,(R Z4306 u86 86),Z718,Z718⟩,⟨(R u32 Z1503 32),(R Z5414 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2396 u102 102),Z7238,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R Z4748 u120 120),Z967,Z967⟩,⟨(R u38 Z1879 38),Z6218,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2636 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z5039 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2045 38),Z6907,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2852 127),Z7742,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4152,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1381,(R Z5315 u86 86),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z7107,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u122 Z3112 122)⟩,⟨⟨(R u79 Z745 79),Z4442,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5614 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2477 u44 44),(R (R Z7267 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3652,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u68 Z1010 68),(R (R Z4796 u86 86) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1930 38),Z6458,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2681,Z7650,Z2681,Z2681⟩⟩,⟨⟨(R Z403 u88 88),Z3873,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5099 u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2083,Z6971,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z7763,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4204,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1418 u26 26),(R Z5353 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2344,Z7150,Z2344,Z2344⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z762 15),Z4568,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1723 38),(R Z5787 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2524 49),Z7340,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4661 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,Z6054,Z1797,Z1797⟩,⟨(R u49 Z2545 49),Z7395,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R Z4905 u86 86),Z1075,Z1075⟩,⟨Z2001,(R (R Z6584 u44 44) u108 108),Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z7689,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,⟨Z1274,(R Z5196 u86 86),Z1274,Z1274⟩,⟨Z2133,Z6999,Z2133,Z2133⟩,⟨(R u122 Z3012 122),(R (R Z7808 u44 44) u108 108),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z703,(R Z4284 u86 86),Z703,Z703⟩,⟨Z1480,(R (R Z5400 u86 86) u120 120),Z1480,Z1480⟩,⟨Z2367,(R (R Z7197 u44 44) u108 108),Z2367,Z2367⟩,Z3223⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R u68 Z1848 68),Z6182,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2596 49),(R (R Z7456 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z284,Z3761,Z284,Z284⟩,⟨Z1093,(R (R Z4949 u86 86) u120 120),Z1093,Z1093⟩,⟨(R u38 Z2033 38),(R (R Z6674 u44 44) u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7723 u44 44) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5274 u120 120),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2180,Z7023,Z2180,Z2180⟩,⟨Z3080,Z7849,Z3080,Z3080⟩⟩,⟨⟨Z722,Z4332,Z722,Z722⟩,⟨Z1510,Z5436,Z1510,Z1510⟩,⟨(R Z2400 u102 102),(R (R Z7243 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z972,(R Z4765 u120 120),Z972,Z972⟩,⟨Z1912,(R (R Z6274 u44 44) u108 108),Z1912,Z1912⟩,⟨Z2655,(R (R Z7618 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5055 u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2049,(R (R Z6912 u44 44) u108 108),Z2049,Z2049⟩,⟨(R u24 Z2872 24),Z7746,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u68 Z593 68),Z4164,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1390,(R Z5321 u86 86),Z1390,Z1390⟩,⟨Z2303,Z7116,Z2303,Z2303⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z749 79),Z4456,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5647 u120 120),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2495,Z7274,Z2495,Z2495⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3661,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1023,Z4809,Z1023,Z1023⟩,⟨(R u38 Z1934 38),(R (R Z6474 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2689,Z7658,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5135 u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2089,(R (R Z6977 u44 44) u108 108),Z2089,Z2089⟩,⟨(R u122 Z2992 122),Z7770,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4224,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1428,(R Z5361 u86 86),Z1428,Z1428⟩,⟨Z2349,(R (R Z7164 u44 44) u108 108),Z2349,Z2349⟩,(R Z3200 u58 58)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4578 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1759 u102 102),(R Z5835 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2528 113),Z7353,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z886 u26 26),Z4672,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1813,Z6086,Z1813,Z1813⟩,⟨(R u113 Z2568 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),Z4924,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2007,(R (R Z6612 u44 44) u108 108),Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z7695,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5202 u86 86),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2141,Z7007,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z7818 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z708,(R Z4294 u86 86),Z708,Z708⟩,⟨Z1493,(R Z5404 u86 86),Z1493,Z1493⟩,⟨Z2378,Z7225,Z2378,Z2378⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3557,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,Z4720,Z950,Z950⟩,⟨Z1856,Z6196,Z1856,Z1856⟩,⟨(R u113 Z2621 113),(R (R Z7463 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3765,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,Z4981,Z1129,Z1129⟩,⟨Z2037,(R (R Z6682 u44 44) u108 108),Z2037,Z2037⟩,⟨Z2806,Z7730,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z545 79),(R Z4110 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1362 u31 31),(R Z5295 u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2189,Z7031,Z2189,Z2189⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u15 Z728 15),Z4352,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1520,(R Z5485 u120 120),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7250,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R Z4784 u86 86),Z979,Z979⟩,⟨(R Z1919 u102 102),(R (R Z6330 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z7640,Z2665,Z2665⟩⟩,⟨⟨Z349,Z3859,Z349,Z349⟩,⟨(R u24 Z1188 24),(R Z5073 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2065,(R (R Z6927 u44 44) u108 108),Z2065,Z2065⟩,⟨Z2912,Z7751,Z2912,Z2912⟩⟩,⟨⟨(R u68 Z608 68),Z4176,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u32 Z1399 32),(R Z5326 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2319,Z7129,Z2319,Z2319⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z753 79),Z4476,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5764,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,(R (R Z7283 u44 44) u108 108),Z2504,Z2504⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3672,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1044,Z4836,Z1044,Z1044⟩,⟨(R u38 Z1939 38),Z6494,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2696 u120 120),Z7664,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨Z2108,Z6982,Z2108,Z2108⟩,⟨(R u122 (R u90 Z2998 90) 122),Z7780,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4240,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1435 90),(R Z5377 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2353 38),Z7177,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u122 Z3209 122)⟩,⟨⟨(R u79 Z786 79),Z4624,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),(R Z5850 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z7359,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),Z4636,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1773,Z5865,Z1773,Z1773⟩,⟨(R u113 Z2537 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u68 Z193 68),Z3686,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1064,(R Z4880 u120 120),Z1064,Z1064⟩,⟨(R u38 Z1944 38),(R (R Z6550 u44 44) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2705 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3985 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1260 u26 26),Z5183,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2115,Z6992,Z2115,Z2115⟩,⟨(R u122 Z3005 122),Z7794,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z691,Z4252,Z691,Z691⟩,⟨Z1452,(R Z5390 u86 86),Z1452,Z1452⟩,⟨Z2360,Z7185,Z2360,Z2360⟩,(R u122 Z3215 122)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z905 90),(R Z4683 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1819,Z6138,Z1819,Z1819⟩,⟨(R u113 Z2573 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3735,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1086,(R Z4940 u86 86),Z1086,Z1086⟩,⟨Z2025,(R (R Z6636 u44 44) u108 108),Z2025,Z2025⟩,⟨(R u38 Z2765 38),Z7705,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u90 Z502 90),Z4056,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1325 90),(R Z5207 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2159 u44 44) u58 58),Z7013,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3056 127),Z7830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z715,(R (R Z4302 u86 86) u120 120),Z715,Z715⟩,⟨Z1499,(R Z5411 u86 86),Z1499,Z1499⟩,⟨Z2390,(R (R Z7233 u44 44) u108 108),Z2390,Z2390⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z964,(R Z4735 u86 86),Z964,Z964⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R Z5018 u120 120),Z1174,Z1174⟩,⟨(R u38 Z2042 38),Z6902,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2847 127),Z7738,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,(R Z5310 u120 120),Z1369,Z1369⟩,⟨Z2235,(R (R Z7063 u44 44) u108 108),Z2235,Z2235⟩,Z3106⟩,⟨⟨(R u79 Z742 79),Z4432,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u90 Z1545 90),(R Z5507 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,(R (R Z7260 u44 44) u108 108),Z2454,Z2454⟩,(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3641,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),(R Z4793 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1927 38),Z6438,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2670,(R (R Z7647 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z390 68),Z3864,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5085 u86 86) u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6943,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7759 u44 44) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4192 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1412 32),(R (R Z5349 u86 86) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2338,(R (R Z7140 u44 44) u108 108),Z2338,Z2338⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z759 15),(R Z4504 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5776 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z7300,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4652,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R Z5872 u120 120),Z1789,Z1789⟩,⟨Z2541,(R (R Z7388 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z213 1),Z3704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R Z4898 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1978,Z6562,Z1978,Z1978⟩,⟨(R u113 Z2727 113),Z7683,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2125,(R (R Z6996 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u122 (R u90 Z3009 90) 122),Z7801,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z696,(R Z4274 u86 86),Z696,Z696⟩,⟨(R Z1470 u31 31),(R Z5395 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2364,Z7192,Z2364,Z2364⟩,(R u122 Z3220 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R Z4698 u120 120),Z934,Z934⟩,⟨(R (R Z1840 u4 4) u44 44),Z6158,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2577 113),Z7450,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3758,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1090 24),(R Z4946 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,⟨Z2775,Z7715,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5244 u120 120),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u122 Z2170 122),Z7019,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3063 127),(R (R Z7843 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z719,(R Z4308 u86 86),Z719,Z719⟩,⟨(R u32 Z1504 32),(R (R Z5415 u86 86) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2397,Z7239,Z2397,Z2397⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4749,Z969,Z969⟩,⟨Z1891,Z6220,Z1891,Z1891⟩,⟨Z2645,(R (R Z7583 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R Z5044 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2046 38),Z6908,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2855 u120 120),(R (R Z7743 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z4158,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1382,(R Z5317 u86 86),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z7112,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3115⟩,⟨⟨(R u79 Z746 79),Z4444,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5615,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z7268,Z2478,Z2478⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3654,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u68 Z1012 68),(R Z4797 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z1931 38),Z6462,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2682,Z7653,Z2682,Z2682⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5124 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2084,Z6972,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z7764,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4208,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1422 90),(R Z5356 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2345,(R (R Z7153 u44 44) u108 108),Z2345,Z2345⟩,Z3175⟩,⟨⟨(R u15 Z763 15),Z4572,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1726,(R Z5820 u120 120),Z1726,Z1726⟩,⟨(R u113 Z2525 113),Z7341,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4663 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,Z6070,Z1798,Z1798⟩,⟨(R u49 Z2547 49),Z7423,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1077 24),(R Z4918 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2002,Z6590,Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z7690,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4028,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1280,(R Z5198 u86 86),Z1280,Z1280⟩,⟨Z2134,Z7002,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R Z7809 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z704,(R Z4286 u86 86),Z704,Z704⟩,⟨Z1481,(R Z5401 u86 86),Z1481,Z1481⟩,⟨(R u38 Z2368 38),Z7199,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3227⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z4710 u120 120),Z941,Z941⟩,⟨Z1850,Z6186,Z1850,Z1850⟩,⟨(R u49 Z2597 49),Z7459,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3762,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1094,(R Z4950 u86 86),Z1094,Z1094⟩,⟨(R u38 Z2034 38),(R (R Z6676 u44 44) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7724 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),Z4100,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1335 90),Z5288,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u122 Z2181 122),(R (R Z7027 u44 44) u108 108),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3089⟩,⟨⟨Z723,Z4340,Z723,Z723⟩,⟨(R u32 Z1514 32),(R Z5440 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7245,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3616,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z974,(R Z4768 u86 86),Z974,Z974⟩,⟨Z1913,(R (R Z6276 u44 44) u108 108),Z1913,Z1913⟩,⟨Z2658,(R (R Z7623 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1185 24),(R Z5057 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2050,Z6914,Z2050,Z2050⟩,⟨(R u24 Z2875 24),Z7748,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u68 Z599 68),Z4166,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1392,(R Z5323 u86 86),Z1392,Z1392⟩,⟨Z2304,(R (R Z7123 u44 44) u108 108),Z2304,Z2304⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z750 79),(R Z4458 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5650 u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2501 u108 108),Z7275,(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3666,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1025,(R Z4810 u120 120),Z1025,Z1025⟩,⟨(R u38 Z1935 38),(R (R Z6476 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2693,Z7660,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),Z5137,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2090,Z6978,Z2090,Z2090⟩,⟨(R u122 Z2994 122),(R (R Z7771 u44 44) u108 108),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4228,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1429,(R Z5362 u86 86),Z1429,Z1429⟩,⟨(R u38 Z2350 38),(R (R Z7165 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3201⟩,⟨⟨(R u15 Z767 15),(R Z4580 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1760 u102 102),(R Z5836 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2529 113),Z7354,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z887,Z4676,Z887,Z887⟩,⟨Z1814,Z6090,Z1814,Z1814⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7431,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,(R Z4934 u120 120),Z1081,Z1081⟩,⟨Z2009,Z6614,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z7698,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4038 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1319 90),(R Z5203 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2143,Z7009,Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z710,(R Z4296 u86 86),Z710,Z710⟩,⟨Z1494,(R (R Z5405 u86 86) u120 120),Z1494,Z1494⟩,⟨Z2381,Z7227,Z2381,Z2381⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3559,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z951,(R Z4722 u120 120),Z951,Z951⟩,⟨(R u68 Z1857 68),Z6198,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2622 113),(R (R Z7469 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3767,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R Z4988 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2038,(R (R Z6684 u44 44) u108 108),Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z7734,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1363 u31 31),Z5297,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2211 u44 44),Z7032,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z731 15),Z4356,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1525 u26 26),(R Z5491 u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7252 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z981 24),(R Z4786 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1920 u102 102),Z6410,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2666,Z7641,Z2666,Z2666⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨(R u24 Z1189 24),(R Z5075 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2074,Z6929,Z2074,Z2074⟩,⟨(R u49 Z2930 49),Z7752,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4180 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u32 Z1400 32),(R Z5342 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2326,Z7130,Z2326,Z2326⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z754 79),Z4482,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5765 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u108 108),(R (R Z7284 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3318⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3680,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1045,(R Z4846 u120 120),Z1045,Z1045⟩,⟨(R u38 Z1940 38),Z6498,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2697,Z7665,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1247,(R Z5169 u120 120),Z1247,Z1247⟩,⟨Z2109,Z6984,Z2109,Z2109⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R Z7782 u44 44) u108 108),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z671,(R Z4242 u120 120),Z671,Z671⟩,⟨(R u90 Z1436 90),(R Z5378 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u38 Z2356 38),Z7178,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u122 Z3210 122)⟩,⟨⟨(R u79 Z788 79),Z4626,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,(R Z5851 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z7360,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4638 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,(R Z5866 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2538 113),Z7380,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3688,Z194,Z194⟩,⟨Z1065,(R Z4886 u120 120),Z1065,Z1065⟩,⟨(R u38 Z1948 38),(R (R Z6551 u44 44) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2706 49),(R (R Z7678 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z455,(R Z3986 u86 86),Z455,Z455⟩,⟨(R u90 Z1262 90),Z5186,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2116,Z6993,Z2116,Z2116⟩,⟨(R u122 (R u90 Z3006 90) 122),Z7797,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z693,(R Z4254 u86 86),Z693,Z693⟩,⟨Z1454,(R Z5391 u86 86),Z1454,Z1454⟩,⟨Z2361,Z7186,Z2361,Z2361⟩,(R u122 Z3216 122)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R Z4684 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1821,(R (R Z6150 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2574 113),Z7441,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z261,Z3738,Z261,Z261⟩,⟨(R u24 Z1087 24),(R Z4942 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2027,Z6642,Z2027,Z2027⟩,⟨(R u38 Z2767 38),(R (R Z7707 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4058 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1326 90),Z5212,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7014,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 Z3057 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z716,(R (R Z4303 u86 86) u120 120),Z716,Z716⟩,⟨Z1500,(R (R Z5412 u86 86) u120 120),Z1500,Z1500⟩,⟨Z2393,Z7235,Z2393,Z2393⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z965,Z4736,Z965,Z965⟩,⟨(R u38 Z1873 38),(R (R Z6214 u44 44) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2634 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5019,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2043 38),Z6905,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2849 127),Z7739,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z562,Z4140,Z562,Z562⟩,⟨Z1375,(R Z5311 u120 120),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z7078,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u122 Z3108 122)⟩,⟨⟨(R u79 Z743 79),Z4438,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5591,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2475 u44 44),Z7263,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3642,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1004 68),(R Z4794 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1928 38),Z6442,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2671,Z7648,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z392 68),Z3866,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u24 Z1194 24),(R Z5086 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2081 u120 120),Z6944,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7760 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4196,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1413 32),(R Z5350 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2342,(R (R Z7147 u44 44) u108 108),Z2342,Z2342⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z760 15),Z4512,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5783 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z7336,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4656,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z6034,Z1791,Z1791⟩,⟨(R u49 Z2542 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3706,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R Z4901 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1990,Z6564,Z1990,Z1990⟩,⟨(R u113 Z2731 113),Z7685,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4018,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1268 90),(R Z5193 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2130,Z6997,Z2130,Z2130⟩,⟨(R u122 (R u90 Z3010 90) 122),(R (R Z7803 u44 44) u108 108),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z697,(R Z4276 u86 86),Z697,Z697⟩,⟨(R Z1471 u31 31),(R Z5396 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u38 Z2365 38),Z7193,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u122 Z3221 122)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z4700 u120 120),Z938,Z938⟩,⟨(R (R Z1843 u4 4) u44 44),Z6162,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2594,Z7451,Z2594,Z2594⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨(R u24 Z1091 24),(R Z4947 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2031 38),Z6662,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7716,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z4084,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5245,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R u122 Z2172 122),Z7020,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3068,(R (R Z7844 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z720,(R Z4312 u86 86),Z720,Z720⟩,⟨Z1508,(R (R Z5416 u86 86) u120 120),Z1508,Z1508⟩,⟨(R Z2398 u102 102),Z7240,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4752 u86 86),Z970,Z970⟩,⟨Z1897,Z6222,Z1897,Z1897⟩,⟨Z2647,(R (R Z7592 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,(R Z5051 u120 120),Z1181,Z1181⟩,⟨Z2047,Z6909,Z2047,Z2047⟩,⟨(R u24 Z2866 24),Z7744,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4160,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1388,(R Z5319 u86 86),Z1388,Z1388⟩,⟨Z2241,(R (R Z7113 u44 44) u108 108),Z2241,Z2241⟩,(R Z3122 u108 108)⟩,⟨⟨(R u79 Z747 79),Z4448,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5635 u120 120),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2479 u44 44),Z7270,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3656,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u68 Z1016 68),(R Z4798 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1932 38),Z6466,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2687,(R (R Z7655 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),Z5128,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2086,Z6974,Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z7766,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4214,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1423 90),(R Z5359 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2347,(R (R Z7158 u44 44) u108 108),Z2347,Z2347⟩,Z3197⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4574,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1727,(R Z5825 u120 120),Z1727,Z1727⟩,⟨(R u113 Z2526 113),(R (R Z7348 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4664 u120 120),Z864,Z864⟩,⟨Z1799,(R (R Z6082 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u49 Z2548 49),Z7424,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),Z4920,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2004,Z6608,Z2004,Z2004⟩,⟨(R u113 Z2739 113),(R (R Z7692 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4032,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1287,(R Z5200 u86 86),Z1287,Z1287⟩,⟨Z2135,(R (R Z7004 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z705,(R Z4288 u86 86),Z705,Z705⟩,⟨Z1482,(R Z5402 u86 86),Z1482,Z1482⟩,⟨Z2375,Z7200,Z2375,Z2375⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z948,(R Z4712 u120 120),Z948,Z948⟩,⟨(R u68 Z1851 68),Z6190,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2598 49),Z7461,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1095,(R Z4951 u86 86),Z1095,Z1095⟩,⟨Z2035,(R (R Z6678 u44 44) u108 108),Z2035,Z2035⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7725 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z543 79),Z4104,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,(R Z5289 u120 120),Z1341,Z1341⟩,⟨(R u122 Z2182 122),(R (R Z7028 u44 44) u108 108),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R (R Z3092 u44 44) u58 58)⟩,⟨⟨(R u15 Z726 15),Z4344,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1515 32),(R Z5451 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z975 24),Z4769,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1917,Z6298,Z1917,Z1917⟩,⟨Z2661,(R (R Z7624 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u79 Z344 79),Z3854,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1186 24),Z5068,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2061,Z6915,Z2061,Z2061⟩,⟨(R u24 Z2878 24),(R (R Z7749 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u68 Z602 68),Z4168,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1393,(R (R Z5324 u86 86) u120 120),Z1393,Z1393⟩,⟨Z2315,Z7124,Z2315,Z2315⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z751 79),(R Z4460 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,(R Z5651 u120 120),Z1659,Z1659⟩,⟨(R Z2502 u108 108),Z7276,(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3668,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1027,Z4811,Z1027,Z1027⟩,⟨(R u38 Z1936 38),Z6482,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2694 u120 120),(R (R Z7662 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5149,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2093,Z6979,Z2093,Z2093⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z7777 u44 44) u108 108),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4232,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1430,(R Z5374 u86 86),Z1430,Z1430⟩,⟨Z2351,Z7168,Z2351,Z2351⟩,(R Z3203 u58 58)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4588,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1761 u102 102),(R Z5840 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2530 113),Z7355,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),Z4680,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨(R u113 Z2570 113),Z7432,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨Z2010,Z6622,Z2010,Z2010⟩,⟨Z2750,(R (R Z7700 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z498,(R Z4040 u120 120),Z498,Z498⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5204 u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2145,Z7010,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R (R Z7824 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z711,(R Z4298 u86 86),Z711,Z711⟩,⟨Z1495,(R Z5406 u86 86),Z1495,Z1495⟩,⟨Z2384,Z7228,Z2384,Z2384⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3561,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z952,(R Z4724 u120 120),Z952,Z952⟩,⟨(R u68 Z1860 68),Z6202,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2623 113),Z7471,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3771,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,Z4989,Z1167,Z1167⟩,⟨Z2039,Z6702,Z2039,Z2039⟩,⟨(R u63 Z2815 63),Z7735,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4120,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1364 u31 31),(R Z5300 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2212 u44 44),Z7034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3097 u44 44) u58 58)⟩,⟨⟨(R u15 Z732 15),(R Z4358 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u90 Z1532 90),(R Z5500 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7253,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z983 24),(R Z4789 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1922 u102 102),Z6414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2667,Z7643,Z2667,Z2667⟩⟩,⟨⟨(R Z375 u4 4),Z3861,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5078 u86 86),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6930,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u49 Z2932 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨(R u32 Z1401 32),(R Z5345 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2327,(R (R Z7132 u44 44) u108 108),Z2327,Z2327⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z755 79),Z4490,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5766,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z7285 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3682,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1046,Z4864,Z1046,Z1046⟩,⟨(R u38 Z1941 38),(R (R Z6514 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2698 u120 120),(R (R Z7668 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1256 u26 26),Z5173,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2110,(R (R Z6987 u44 44) u108 108),Z2110,Z2110⟩,⟨(R u122 Z3002 122),(R (R Z7787 u44 44) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z688,(R Z4243 u120 120),Z688,Z688⟩,⟨Z1440,(R (R Z5379 u86 86) u120 120),Z1440,Z1440⟩,⟨(R u38 Z2357 38),Z7180,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3211⟩,⟨⟨(R u79 Z789 79),Z4628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1770,(R Z5857 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2534 113),Z7363,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4640 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1775,(R Z5869 u120 120),Z1775,Z1775⟩,⟨(R u113 Z2539 113),Z7381,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1069,(R Z4891 u120 120),Z1069,Z1069⟩,⟨(R u38 Z1950 38),(R (R Z6552 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2707 49),(R (R Z7679 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z459,(R Z3988 u86 86),Z459,Z459⟩,⟨(R u90 Z1264 90),Z5189,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2121,Z6994,Z2121,Z2121⟩,⟨(R u122 (R u90 Z3007 90) 122),(R (R Z7798 u44 44) u108 108),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z694,(R Z4256 u86 86),Z694,Z694⟩,⟨Z1464,(R Z5393 u86 86),Z1464,Z1464⟩,⟨(R u38 Z2362 38),Z7190,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3217⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨Z1824,(R (R Z6152 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7442,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u38 Z262 38),Z3739,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1088 24),(R Z4944 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2028,(R (R Z6654 u44 44) u108 108),Z2028,Z2028⟩,⟨(R u38 Z2769 38),Z7710,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z507,(R Z4059 u86 86),Z507,Z507⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5214,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2167,(R (R Z7017 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z717,(R (R Z4304 u86 86) u120 120),Z717,Z717⟩,⟨(R u32 Z1502 32),(R Z5413 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2395 u102 102),Z7236,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3587,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z4738,Z966,Z966⟩,⟨(R u38 Z1874 38),(R (R Z6216 u44 44) u108 108),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2635 113),Z7486,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R Z5033 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2044 38),Z6906,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2850 127),Z7741,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨Z1376,(R Z5314 u86 86),Z1376,Z1376⟩,⟨(R Z2237 u108 108),(R (R Z7102 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u122 Z3110 122)⟩,⟨⟨(R u79 Z744 79),Z4440,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5595 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u44 44),Z7266,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3649,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u68 Z1006 68),(R Z4795 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1929 38),Z6454,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2673,Z7649,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z397 68),Z3868,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u24 Z1195 24),Z5090,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6966 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2952 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4202,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,(R Z5351 u86 86),Z1414,Z1414⟩,⟨Z2343,Z7148,Z2343,Z2343⟩,(R u127 Z3165 127)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4560,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1712,(R Z5786 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2518 49),(R (R Z7338 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4660,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,Z6036,Z1796,Z1796⟩,⟨(R u49 Z2544 49),(R (R Z7390 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3707,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R Z4902 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1998,(R (R Z6582 u44 44) u108 108),Z1998,Z1998⟩,⟨(R u113 Z2732 113),Z7688,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4020,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1273,(R Z5195 u86 86),Z1273,Z1273⟩,⟨Z2131,Z6998,Z2131,Z2131⟩,⟨(R u122 (R u90 Z3011 90) 122),Z7804,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨Z702,(R Z4282 u86 86),Z702,Z702⟩,⟨Z1478,(R Z5397 u86 86),Z1478,Z1478⟩,⟨(R u38 Z2366 38),Z7195,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u122 Z3222 122)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z939,Z4704,Z939,Z939⟩,⟨(R (R Z1844 u4 4) u44 44),Z6174,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u49 Z2595 49),Z7454,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,⟨(R u24 Z1092 24),(R Z4948 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2032 38),Z6666,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7718 u44 44) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4092,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5255 u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u122 Z2179 122),(R (R Z7022 u44 44) u108 108),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3071,(R (R Z7846 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z721,Z4320,Z721,Z721⟩,⟨Z1509,(R Z5417 u86 86),Z1509,Z1509⟩,⟨(R Z2399 u102 102),Z7241,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z971 24),Z4753,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1911,Z6226,Z1911,Z1911⟩,⟨Z2652,(R (R Z7600 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z340 79),Z3828,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1183 24),(R Z5054 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2048,Z6910,Z2048,Z2048⟩,⟨Z2871,Z7745,Z2871,Z2871⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4162,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1389,(R Z5320 u86 86),Z1389,Z1389⟩,⟨Z2300,Z7115,Z2300,Z2300⟩,Z3124⟩,⟨⟨(R u79 Z748 79),Z4452,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5640 u120 120),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2494,(R (R Z7273 u44 44) u108 108),Z2494,Z2494⟩,(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3658,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1018 u88 88),Z4806,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1933 38),Z6472,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2688,Z7657,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5134,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2087,Z6975,Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z7769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4216,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1424 90),(R (R Z5360 u86 86) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R (R Z7163 u44 44) u108 108),Z2348,Z2348⟩,(R Z3198 u58 58)⟩,⟨⟨(R u15 Z765 15),Z4576,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1736,(R Z5832 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z7350,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),Z4668,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1812,(R (R Z6084 u44 44) u108 108),Z1812,Z1812⟩,⟨(R u49 Z2551 49),Z7427,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1079 24),(R Z4921 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2006,(R (R Z6610 u44 44) u108 108),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z7694,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4034,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1315 90),(R Z5201 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2136,Z7006,Z2136,Z2136⟩,⟨(R u63 Z3031 63),Z7815,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z706,(R Z4292 u86 86),Z706,Z706⟩,⟨Z1490,(R Z5403 u86 86),Z1490,Z1490⟩,⟨Z2377,(R (R Z7222 u44 44) u108 108),Z2377,Z2377⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z949,Z4716,Z949,Z949⟩,⟨(R u68 Z1854 68),Z6194,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2610 49),Z7462,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3764,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1096,(R Z4963 u120 120),Z1096,Z1096⟩,⟨Z2036,(R (R Z6680 u44 44) u108 108),Z2036,Z2036⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7728,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z544 79),Z4108,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1343,Z5293,Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R (R Z7029 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3094 u44 44) u58 58)⟩,⟨⟨(R u15 Z727 15),Z4348,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1516 32),(R Z5470 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7249,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z977 24),(R Z4781 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1918 u102 102),Z6302,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,(R (R Z7638 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z346 79),Z3858,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5070 u120 120),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2063,Z6925,Z2063,Z2063⟩,⟨Z2880,Z7750,Z2880,Z2880⟩⟩,⟨⟨(R u68 Z605 68),Z4172,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1394,(R Z5325 u86 86),Z1394,Z1394⟩,⟨Z2318,Z7128,Z2318,Z2318⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z752 79),Z4468,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5762,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u108 108),(R (R Z7278 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3670,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1037,(R Z4835 u120 120),Z1037,Z1037⟩,⟨(R u38 Z1937 38),Z6486,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2695 u120 120),Z7663,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1205 24),(R Z5154 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2107,Z6980,Z2107,Z2107⟩,⟨(R u122 Z2997 122),Z7779,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1434 90),(R Z5375 u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2352,Z7176,Z2352,Z2352⟩,(R u122 Z3208 122)⟩,⟨⟨(R u79 Z785 79),Z4622,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1762,Z5843,Z1762,Z1762⟩,⟨(R u113 Z2531 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z889 u26 26),(R Z4681 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1817,Z6102,Z1817,Z1817⟩,⟨(R u113 Z2571 113),Z7434,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨Z1083,(R Z4937 u86 86),Z1083,Z1083⟩,⟨Z2016,Z6624,Z2016,Z2016⟩,⟨Z2753,Z7702,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z499 90),Z4048,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5205 u86 86) u120 120),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2154,(R (R Z7011 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z7825 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z712,(R Z4300 u86 86),Z712,Z712⟩,⟨Z1496,(R (R Z5409 u86 86) u120 120),Z1496,Z1496⟩,⟨Z2386,Z7229,Z2386,Z2386⟩,(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z960,(R Z4728 u120 120),Z960,Z960⟩,⟨(R u68 Z1863 68),Z6204,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2624 113),Z7472,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1168,(R Z4999 u120 120),Z1168,Z1168⟩,⟨Z2040,(R (R Z6896 u44 44) u108 108),Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R (R Z7736 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4124,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1366 u31 31),(R Z5304 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2214 u44 44),(R (R Z7048 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u122 Z3099 122)⟩,⟨⟨(R u15 Z735 15),(R Z4360 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u90 Z1533 90),(R Z5503 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z985,(R Z4791 u86 86),Z985,Z985⟩,⟨(R u38 Z1925 38),Z6428,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2668,Z7644,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z380 68),Z3862,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5082 u86 86),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2078 u102 102),Z6935,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7755,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4190 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,(R Z5346 u86 86),Z1404,Z1404⟩,⟨Z2329,Z7133,Z2329,Z2329⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z757 79),Z4492,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5767,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z7288,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3683,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1048,(R Z4865 u120 120),Z1048,Z1048⟩,⟨(R u38 Z1942 38),(R (R Z6516 u44 44) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2699 u120 120),Z7670,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3980,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1257 u26 26),Z5174,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2112,Z6988,Z2112,Z2112⟩,⟨(R u122 Z3003 122),(R (R Z7788 u44 44) u108 108),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z689,(R Z4244 u120 120),Z689,Z689⟩,⟨(R Z1445 u96 96),(R Z5380 u86 86),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2358,Z7181,Z2358,Z2358⟩,Z3212⟩,⟨⟨(R u79 Z791 79),Z4632,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1771,(R Z5860 u120 120),Z1771,Z1771⟩,⟨(R u113 Z2535 113),Z7370,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30573 ok30573)
