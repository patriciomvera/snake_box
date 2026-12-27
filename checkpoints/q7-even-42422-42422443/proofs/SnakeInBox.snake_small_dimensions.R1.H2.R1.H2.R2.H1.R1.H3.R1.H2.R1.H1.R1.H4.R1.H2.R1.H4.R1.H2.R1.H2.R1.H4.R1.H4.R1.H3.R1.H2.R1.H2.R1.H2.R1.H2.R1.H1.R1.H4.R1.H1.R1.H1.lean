import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 6862963493724590800912) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 9150512896649229615148) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 972852292208754696) (lf 7181262891) (lf 7181262891))) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167022219) (lf 756688307798474776) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832836819) (lf 864793390553235514) (lf 14832836819) (lf 14832836819)) (node (lf 16980582645) (lf 11408965674) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 16376103090) (lf 92369446043676) (lf 16376103090) (lf 16376103090)) (node (lf 1794139) (lf 1135043453861691504) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 1044938474622779448) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 972865490711134356) (lf 1008913531800387648) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557187757) (lf 6863008542915004121128) (lf 106115557187757) (lf 106115557187757)) (node (lf 876645) (lf 16376127604) (lf 876645) (lf 876645)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3342675) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7084369458605781860368) (lf 417827) (lf 417827)) (node (lf 14832771269) (lf 8264961095818015064110) (lf 14832771269) (lf 14832771269)) (node (lf 2072749) (lf 13959299084) (lf 2072749) (lf 2072749))) (node (node (lf 909820593553129611) (lf 878297594512916496) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482309) (lf 12885819456) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 14093533240) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 1008913530189774888) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 9150368772665060474908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 114355585286156) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 8560262131081817030716) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 9298023808194401632412) (lf 9150449844055423057960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990891) (lf 1004421476105519154) (lf 1990891) (lf 1990891)) (lf 3490077))) (node (node (node (lf 107762072748165) (lf 3375457) (lf 107762072748165) (lf 107762072748165)) (node (lf 8486285992611741450374) (lf 119856431841296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584161873) (lf 93468420816916) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892722831) (lf 107212048302096) (lf 13892722831) (lf 13892722831)) (node (lf 7583686697) (lf 837753101091291160) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003847) (lf 123159127523406) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 114362497499206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 878307492130979886) (lf 3691192343) (lf 3691192343)) (node (lf 11511308769138242289688) (lf 117658213859356) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101304989) (lf 1004421474092253204) (lf 15101304989) (lf 15101304989)) (lf 9445859000902036996286)) (node (node (lf 121506840682645) (lf 123156241973344) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922720) (lf 1116985074618597416) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455)) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 15570641062) (lf 6862891440528599253016) (lf 15570641062) (lf 15570641062)) (node (lf 15101206673) (lf 113261912113206) (lf 15101206673) (lf 15101206673)) (node (lf 16309182643) (lf 7674692292762348781588) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170760) (lf 963877532842246168) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 8265069170114444247064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 16643981424) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 120960372670546) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301653) (lf 107214598438966) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 6715389554328785485864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 14966898758) (lf 1843297) (lf 1843297)) (lf 17249018049)) (node (node (lf 1564827) (lf 9150269686876188377104) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 8043600165833586163756) (lf 1876165) (lf 1876165)) (node (lf 66528037642341) (lf 1004421478253002834) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 774698308261478416) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 9150566939844758159404) (lf 14698537163) (lf 14698537163)) (node (lf 1925291) (lf 9002947931467330224136) (lf 1925291) (lf 1925291))) (node (node (lf 756688309946753156) (lf 3408255) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832787653) (lf 136351925076026) (lf 14832787653) (lf 14832787653)) (node (lf 2040053) (lf 127554758180906) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 12013756563) (lf 12013756563)) (node (lf 16376103060) (lf 9297915703657241051164) (lf 16376103060) (lf 16376103060)) (node (lf 67626072694859) (lf 122609640030271) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498824769596) (lf 972891874627551288) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269787) (lf 13825064995) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 819747498674798632) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 1004410480183771174) (lf 942187) (lf 942187)) (lf 3326221))) (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 120960239354052) (lf 837765195719196718) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584210991) (lf 15570108428) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 878304191582781456) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 8264925054926368129048) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854691524) (lf 8265069192104676802624) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9150697582724241866934) (lf 16375513144) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 1135014319756378152) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 819740901605031964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 14966489108) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 9002947965552190685254) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025429) (lf 113260637323342) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 119858042454056) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122609103093816) (lf 1990819) (lf 1990819)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 3825541159) (lf 138548129792016) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 108861583835156) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 878287699444989976) (lf 13892706439) (lf 13892706439)) (node (lf 4362444841) (lf 7896071238244798824472) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215052822) (lf 119861129461846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185305) (lf 134153707094086) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 136349911810076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810589) (lf 14966636582) (lf 1810589) (lf 1810589)) (lf 8658067553)) (node (node (lf 8117414157133615939732) (lf 136352529055856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 6862972516317008347180) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 936859779543466058) (lf 6912794663) (lf 6912794663)) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 22541666230281) (lf 22541666230281)) (node (lf 15570641032) (lf 8264843990133075312664) (lf 15570641032) (lf 15570641032)) (node (lf 12470512453668972421186) (lf 136351656640566) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 7748542319452104507412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155233928) (lf 89620399128600) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16308953267) (lf 981868289167409176) (lf 16308953267) (lf 16308953267)) (node (lf 1549291054346977304) (lf 9150548944137946316878) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980598971) (lf 134154915053656) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 927848738104918074) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026797) (lf 8264916056523206393896) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 13960208464) (lf 70925010313249) (lf 70925010313249)) (lf 3187075)) (node (node (lf 1826967) (lf 7084252365015470014480) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 9150422824656682041388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 1099000919121363032) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 12953329817) (lf 6862972500923845558288) (lf 12953329817) (lf 12953329817)) (node (lf 14698504331) (lf 9298167914032467279916) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 972858889278226444) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 107212852977692) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 7600833261072361553944) (lf 3020251149) (lf 3020251149)) (node (lf 14161584277) (lf 9298167921729048674362) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 114361155321906) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 878297596123529256) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 8043555121041219354652) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 14966390792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 990910671452045368) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107389979) (lf 14631067738) (lf 6107389979) (lf 6107389979)) (node (lf 12953559213) (lf 102265856147496) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1004400584847409194) (lf 1925349) (lf 1925349)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 837748703044780048) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139599) (lf 864786793483468846) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943823) (lf 114354578456588) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 6863008534118911098904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269451923604) (lf 1008911877164236864) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 70926621122649) (lf 114361826410556) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1253525) (lf 11543273516) (lf 1253525) (lf 1253525)) (node (lf 31339772715033) (lf 837755300114546716) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305051) (lf 882786897200971796) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 8117540284307098763344) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 981902379597906006) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 138549740404776) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 122610311200824) (lf 7852597349) (lf 7852597349)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3260771) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1008885488885170192) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 102266795671606) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 118757188632596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 878304192119652376) (lf 1140973581) (lf 1140973581)) (node (lf 7583834157) (lf 9298023787849274884120) (lf 7583834157) (lf 7583834157)) (node (lf 118211661586583) (lf 138552827412566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933528) (lf 120959835799626) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14429659287) (lf 1116999921649516590) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 9150512887853136592924) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1564728) (lf 794719) (lf 794719)) (lf 8658034753)) (node (node (lf 86441664369572614215221262) (lf 6198790635077291409424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 783720900679024684) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004423676739420234) (lf 15638257831) (lf 15638257831)) (lf 3326265))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 6346436649659320827928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309215443) (lf 9150566945342316298294) (lf 16309215443) (lf 16309215443)) (node (lf 1675407239156768868) (lf 8117504222524730900500) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3422724115) (lf 878294296783290396) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 1116976278525575192) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384921) (lf 8265123247394833252438) (lf 14564384921) (lf 14564384921)) (node (lf 16846250171) (lf 9002947947960004640806) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107194376) (lf 102265521045562) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860077) (lf 6715398561528040243240) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471083827036192) (lf 14966997074) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3318163)) (node (node (lf 1318945) (lf 6420223621556246741008) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 9150449846254446313516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 7674512142180183867400) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 783705507516235792) (lf 15101075617) (lf 15101075617)) (node (lf 14027415749) (lf 6863008546213539004462) (lf 14027415749) (lf 14027415749)) (node (lf 1925293) (lf 458764) (lf 1925293) (lf 1925293))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 13624270987) (lf 13624270987)) (node (lf 12617883818) (lf 774702706307989528) (lf 12617883818) (lf 12617883818)) (node (lf 14832836757) (lf 113262583201856) (lf 14832836757) (lf 14832836757)) (node (lf 16712130791) (lf 13153894456) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243006692703223812) (lf 11275624488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 9297933718055750565916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1564684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549821) (lf 7748569363040101335100) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698127515) (lf 1335408) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472877) (lf 9297996775047603634216) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 119858445107246) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040714415) (lf 972891874627551244) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 981891930814890000) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3154485265) (lf 9150404799263056248856) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254355) (lf 1135012667536048192) (lf 65426915254355) (lf 65426915254355)) (node (lf 66527500640313) (lf 134153036005436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220741) (lf 1008913530458210348) (lf 1220741) (lf 1220741)) (node (lf 66524816023593) (lf 8265006121918684200988) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 1004413777510744084) (lf 16980353243) (lf 16980353243)) (lf 2023647)) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197728417) (lf 9298140890235679752232) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443580645) (lf 1004417079266902084) (lf 16443580645) (lf 16443580645)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 6198808653873847435288) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 8265006136212335362102) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 8117369114535909539860) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 10939990040) (lf 5435957261) (lf 5435957261)) (node (lf 7583637521) (lf 123155503644696) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061472918) (lf 138553095848026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 120960238452816) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1116978477548830748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 13154115652) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 1564833) (lf 7084234350616960499728) (lf 1564833) (lf 1564833)) (node (lf 178125514752004) (lf 7084369473998944649260) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577781927) (lf 1004421478118785104) (lf 16577781927) (lf 16577781927)) (lf 3506491))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 7084306412609045069848) (lf 102815948431499) (lf 102815948431499)) (node (lf 16309182611) (lf 1135007169977909302) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 111061815083046) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 878304192388087836) (lf 5570256915) (lf 5570256915)) (node (lf 16443220147) (lf 6420223628153316507676) (lf 16443220147) (lf 16443220147)) (node (lf 15101272217) (lf 9150593986731289870426) (lf 15101272217) (lf 15101272217)) (node (lf 68727732084829) (lf 7969840214434912895026) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 119307280490633) (lf 12886237248) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311901) (lf 8264925063722461151272) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 14967079004) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211529)) (node (node (lf 6509830173) (lf 756683909751963664) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080077480) (lf 114358336749576) (lf 136355080077480) (lf 136355080077480)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 7084324422609508073488) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 8265105209906579554348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958123) (lf 7674692286165279014920) (lf 1958123) (lf 1958123))) (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 9150341748868272947224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564352197) (lf 9150449853951027707962) (lf 14564352197) (lf 14564352197)) (node (lf 16980582645) (lf 103365502009386) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 134153036513428) (lf 8264898035527627112476) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398278219) (lf 122605479125012) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619388) (lf 1098981670956531768) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 972861642219094152) (lf 105564055928896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557187741) (lf 7084369471799921393704) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 16375513183) (lf 942181) (lf 942181)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 100065222246416) (lf 1368227) (lf 1368227)) (node (lf 1712325) (lf 819750797209681966) (lf 1712325) (lf 1712325)) (node (lf 138554170441900) (lf 14093533196) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 95667712540696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 136352327729216) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 14496235576) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 92369916395560) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161190) (lf 9297942725255005323292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 122610042732556) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 9002983988851651575868) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 9298023796645367906344) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1099000916571226162) (lf 1925315) (lf 1925315)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 123154966773776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8191291231262545068174) (lf 8265105211006091182126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323209296) (lf 97866467393556) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222795) (lf 1116999919636250640) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 9150422813661565763608) (lf 4362461201) (lf 4362461201)) (node (lf 47834326425623) (lf 13825343566) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 115462009143366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 11678277678) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 1004423673115541524) (lf 16980386013) (lf 16980386013)) (lf 2105473)) (node (node (lf 121508719730837) (lf 123158389456992) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 1134999473396514856) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 1004418178912763974) (lf 7449944167) (lf 7449944167)) (lf 3326259))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580040) (lf 7084252369413516525592) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329751184) (lf 117659958689846) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 7748479269057321205780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233928) (lf 981891931351760920) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11289920815357025861650) (lf 9150512885654113337368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882073) (lf 16912449648) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 134154512400466) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 1116999922186387510) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 6862963506918730334248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 13557555274) (lf 53332555800657) (lf 53332555800657)) (lf 17248821441)) (node (node (lf 1826971) (lf 6420169578360718196752) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 9150404810258172526636) (lf 1613957) (lf 1613957)) (node (lf 66528037642281) (lf 1004423677276291154) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 9150359758868735950864) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 9298140892434703007788) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 9932275724) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 6862963498122637312024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482323) (lf 138550948364346) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 134151828045866) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 774711505823563816) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 6420241642551826022428) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 134155384815679) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599029) (lf 990906273405468728) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 9150404808059149271080) (lf 16980091067) (lf 16980091067)) (node (lf 876579) (lf 1004418176765280294) (lf 876579) (lf 876579)) (lf 3211535))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 9297978747454954586128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 9150422825756193669166) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 16375513100) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652997286160605188) (lf 864780748316999696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 855780147877691534) (lf 783709905562746904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990910679371776148) (lf 9298086860234290741312) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 878304193461829676) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 9150404801462079504412) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846489067610) (lf 1004393986301149204) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105583) (lf 7969930299621600002122) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521677) (lf 113262784806990) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581247) (lf 123156577386536) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 122609640030264) (lf 1597603) (lf 1597603)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 8043708236831480463376) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 1116988373153480750) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 111060607123476) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 878296495538143256) (lf 13892968591) (lf 13892968591)) (node (lf 3020234769) (lf 8265006119719660945432) (lf 3020234769) (lf 3020234769)) (node (lf 119311441748167) (lf 123159664394326) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 114362765934666) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268893331) (lf 981891932828155950) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 138548935098396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 14966669354) (lf 16980353181) (lf 16980353181)) (lf 8658067521)) (node (node (lf 990895282853224602) (lf 138551552344176) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 702645112269930520) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 138550679928886) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407239156768882) (lf 7969903248337021779988) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 114359947894920) (lf 107212585173016) (lf 114359947894920) (lf 114359947894920)) (node (lf 12550824083) (lf 9298140881439586730008) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510616) (lf 981897975981359182) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315739) (lf 134155183489116) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054144109948558278664) (lf 963877535123947578) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 774711502401011752) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537232) (lf 13959422032) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3219847)) (node (node (lf 1564815) (lf 85771570872336) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 105564659515436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 9126903816) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 7084333429808762830864) (lf 15100813465) (lf 15100813465)) (node (lf 15772246155) (lf 1116987273641852972) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 990873288056143884) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 1597475) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898317) (lf 7895981166252251250712) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400341) (lf 1116994970223247418) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 118759201898546) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 878304193193394216) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 8264916049926136627228) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 122604673761288) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 1044953867785797688) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361555) (lf 14631329882) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 8264979106917989695528) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1004418177033715754) (lf 1990885) (lf 1990885)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806791) (lf 9150449847353957941294) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 118753161838604) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 927831143100301328) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854576788) (lf 9150593972437638709312) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077785) (lf 118759872987196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 13087637548) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 9150422815860589019164) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 1004410478975811604) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 8560262142076933308496) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 8265105207707556298792) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 134155384815672) (lf 7047258181) (lf 7047258181)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 9150593946049359642640) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 837769593765707830) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 120956211920916) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143082815497) (lf 864780748853870616) (lf 18143082815497) (lf 18143082815497)) (node (lf 7583670289) (lf 113259898847256) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571270) (lf 123159932829786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186392) (lf 134153975529546) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 1008892085954936860) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1826872) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 1319067) (lf 6346364587667236257808) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 9150368781461153497132) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082665643) (lf 6420223625954293252120) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 1008906379606097974) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 8117513229723985657876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 878296495806578716) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 1134990677303492632) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709622509721) (lf 1008923971792142422) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846119099) (lf 7674692304856976687146) (lf 16846119099) (lf 16846119099))) (node (node (lf 84122774184073) (lf 107214866874426) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345441489) (lf 14497079384) (lf 141302345441489) (lf 141302345441489)) (lf 3326211)) (node (node (lf 2214830105) (lf 6715371526736136437776) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 113261241024556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108541542568) (lf 91268592222216) (lf 128108541542568) (lf 128108541542568)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 9150368766067990708240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1712331) (lf 7084369475098456277038) (lf 1712331) (lf 1712331)) (node (lf 2072805) (lf 12616957964) (lf 2072805) (lf 2072805))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 9150359763266782461976) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 117660629778496) (lf 16443449541) (lf 16443449541)) (node (lf 16712130775) (lf 13288128568) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243008891726479364) (lf 13087604776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730988573316399126) (lf 7084333436405832597532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 778252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 7969930291925018607676) (lf 16980353213) (lf 16980353213))) (node (node (lf 12550627475) (lf 1597552) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 105564391079976) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 123156980039726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1076488969238724782) (lf 990906273405468684) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 7583686701) (lf 9297978751853001097240) (lf 7583686701) (lf 7583686701)) (node (lf 48934106587159) (lf 9298276011418640646208) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 114362363281476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 94568939651116) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 864776897878818844) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 936830092729516052) (lf 14832853149) (lf 14832853149)) (lf 2023615)) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115624304800) (lf 1008898683024703528) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 1004418178778546244) (lf 15638241477) (lf 15638241477)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 6346382606463792283672) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206735) (lf 864791191529979958) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 936830091722686484) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957257) (lf 13087473688) (lf 5435957257) (lf 5435957257)) (node (lf 7583834129) (lf 10201464856) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 15033303136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 127557308317776) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 927848737836482614) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1134992876326748188) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 14966882372) (lf 1827035) (lf 1827035)) (lf 17249050849)) (node (node (lf 1826977) (lf 83572547584016) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 100067101294636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 990906273606893648) (lf 15503777959) (lf 15503777959)) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167038635) (lf 92369177608216) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 105565599039546) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 114360350015526) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (node (lf 16443138197) (lf 6715371533333206204444) (lf 16443138197) (lf 16443138197)) (node (lf 16711884953) (lf 1117015860944175200) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084797) (lf 8117540267814424346674) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (node (lf 68723570745373) (lf 783718701655769128) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 15570821224) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227913)) (node (node (lf 2214797329) (lf 9150341744470226436112) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 11543642156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 118756383326216) (lf 1925227) (lf 1925227)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 90119) (lf 90119)) (node (lf 6510092321) (lf 94567664025616) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 9150548925446248644652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056427) (lf 7969930263337716285448) (lf 2056427) (lf 2056427))) (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8633913991695816810658) (lf 9297915701458217795608) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443449555) (lf 123157785346106) (lf 16443449555) (lf 16443449555)) (node (lf 16712114405) (lf 114360618450986) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 107212853608476) (lf 12013723795) (lf 12013723795)) (node (lf 16376021140) (lf 756690506821730332) (lf 16376021140) (lf 16376021140)) (node (lf 67626206978123) (lf 1826879) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 936859778536783928) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 972865490711134344) (lf 107215269527616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139101174472891) (lf 100066832859176) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 16376389748) (lf 876647) (lf 876647)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 7600878292670588829712) (lf 1400995) (lf 1400995)) (node (lf 1810641) (lf 9297978763947629002798) (lf 1810641) (lf 1810641)) (node (lf 1957999) (lf 14496235532) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 878301992559493136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 7600842268271616311320) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 138551351017536) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 14764703800) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 107213658914856) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 7084369465202851627036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 122610311200780) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 9003056046445689634876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 113260972589096) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 122608700391480) (lf 1925283) (lf 1925283)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 9664593936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 9150548926545760272430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 9932570644) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 1134996725959720976) (lf 13892706443) (lf 13892706443)) (node (lf 7583834159) (lf 9297996766251510611992) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151174) (lf 136353267253326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 118760544075846) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 13087653934) (lf 3691175955) (lf 3691175955)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1099000914557960212) (lf 15101304989) (lf 15101304989)) (lf 8658067577)) (node (node (lf 846764701413228692) (lf 1117015865977405536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004421477447696454) (lf 7047274567) (lf 7047274567)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 85772107743256) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7969840197942238478356) (lf 2007157) (lf 2007157))) (node (node (lf 114358941237384) (lf 1008895936929988632) (lf 114358941237384) (lf 114358941237384)) (node (lf 12550856883) (lf 963853890657894424) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 138555109113976) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 120960775323736) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945329673) (lf 1135014320695902262) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 7084324435803647606824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313305) (lf 13556768842) (lf 70925010313305) (lf 70925010313305)) (lf 1157563659344150720)) (node (node (lf 1237135) (lf 6715317483540607893520) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 102266124582956) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 1099000918718709842) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 9297933711458680799248) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 1008900882047959084) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 909808493555515404) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 14832787605) (lf 1008908578629353530) (lf 14832787605) (lf 14832787605)) (node (lf 2072821) (lf 11945836594) (lf 2072821) (lf 2072821))) (node (node (lf 14161436819) (lf 878296496611885096) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 7084324429206577840156) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 1004384089891045384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599005) (lf 1044949469739221048) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107144219) (lf 13826023502) (lf 6107144219) (lf 6107144219)) (node (lf 103916399599773) (lf 9297978760649094119464) (lf 103916399599773) (lf 103916399599773)) (node (lf 106994141370981130044981282) (lf 1004421475300212774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3211609) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7084387473004291375120) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 105564793733166) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960495) (lf 765703198936973324) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 878307490117713936) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 9150368770466037219352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854691476) (lf 8265105220901695832128) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528440393833) (lf 108864268189756) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 864785697394393132) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 102265050841116) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567305453124927516) (lf 1004400583371014164) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105567) (lf 7969939310119389642832) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 11275206696) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 118760074313784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 7046766631) (lf 927820695592353808) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 1135002771931398190) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 114359142055956) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 878297595049787416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583670313) (lf 864774698855563288) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415303) (lf 14362214486) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284712) (lf 115462277578826) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 1008913530592428078) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 12819251250) (lf 16980353181) (lf 16980353181)) (lf 8658034801)) (node (node (lf 990895282651873428) (lf 1135043458626453624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1004421477716131914) (lf 16577798375) (lf 16577798375)) (lf 3178809))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 9150287705672744402968) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 927841586313281590) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675405039932162148) (lf 8117477200926966628372) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 1008889886931681304) (lf 16308986035) (lf 16308986035)) (node (lf 15101272279) (lf 1008919573745631310) (lf 15101272279) (lf 15101272279)) (node (lf 16846315707) (lf 134155988795496) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 9150359772062875484200) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 14966980688) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260675)) (node (node (lf 1826959) (lf 702640714223419408) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 8265006130714777223212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 936823494652559368) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 95667175669776) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1135001672419770412) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072811) (lf 11140382732) (lf 2072811) (lf 2072811))) (node (node (lf 5033517067) (lf 119859854393379) (lf 5033517067) (lf 5033517067)) (node (lf 4094009357) (lf 8043555118842196099096) (lf 4094009357) (lf 4094009357)) (node (lf 14832836805) (lf 1135009369001164858) (lf 14832836805) (lf 14832836805)) (node (lf 7986667575) (lf 134152364916786) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 864783498371137576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 774704905331245084) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1004421473286946824) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050813) (lf 1098997064119550008) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 837761897184313384) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 122607492333618) (lf 1876163) (lf 1876163)) (lf 3326229))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 8265006115321614434320) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 9298023799943902789678) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 936852081955274764) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 3154485289) (lf 100065759117336) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 120958896275516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 963877534184423468) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 105563585773596) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 1004411578487455764) (lf 1810651) (lf 1810651)) (node (lf 2056383) (lf 9002983999846767853648) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 117660831318102) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 9298122875837170237480) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 1004411581708681284) (lf 7852564549) (lf 7852564549)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 3825541129) (lf 1116971880479064080) (lf 3825541129) (lf 3825541129)) (node (lf 1513271053890756686) (lf 9150422830154240180278) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662547) (lf 134150351650836) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 878307490654584856) (lf 1140957193) (lf 1140957193)) (node (lf 4362412049) (lf 117657945423896) (lf 4362412049) (lf 4362412049)) (node (lf 8191327264458147414166) (lf 14630649946) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410180968664) (lf 115462680232016) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 9150593952646429409308) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 12819333180) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 1319063) (lf 6420151563962208682000) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 945870277333106768) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218878664843) (lf 6715371531134182948888) (lf 96218878664843) (lf 96218878664843)) (node (lf 16309248211) (lf 9150593966940080570422) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 8117540251321749930004) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570224147) (lf 878297595318222876) (lf 5570224147) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 9298275989428408090648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043033) (lf 1117010363386036310) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298289549712696230074) (lf 7969930282029413957674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307280507017) (lf 1116999922454822970) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738221912093) (lf 7084333443002902364200) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191888) (lf 14967046232) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 2214830097) (lf 7084306408210998558736) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 117659287601196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117020816129425576) (lf 9127264264) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 100067235512366) (lf 1663173) (lf 1663173)) (node (lf 16980418733) (lf 13153894412) (lf 16980418733) (lf 16980418733))) (node (node (lf 13624369291) (lf 756694357259911184) (lf 13624369291) (lf 13624369291)) (node (lf 3154468903) (lf 9297933715856727310360) (lf 3154468903) (lf 3154468903)) (node (lf 14564237461) (lf 119859653066816) (lf 14564237461) (lf 14564237461)) (node (lf 16712130743) (lf 13556596792) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891927830532) (lf 927848736896958504) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 100617327796375) (lf 95667980976156) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1826828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 8117504244514963456060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 8265006128515753967656) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1004417078058942514) (lf 1892547) (lf 1892547)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 11677859886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211049) (lf 990910671452045324) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 9731956871) (lf 9731956871)) (node (lf 4362461225) (lf 7084387477402337886232) (lf 4362461225) (lf 4362461225)) (node (lf 65426915254343) (lf 117661569302606) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 118760409858116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1677910035) (lf 878301994572759086) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 9150449837458353291292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843421) (lf 1004417076045676564) (lf 1843421) (lf 1843421)) (lf 1958111)) (node (node (lf 121506572230805) (lf 1117012567442522202) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922748) (lf 9150593959243499175976) (lf 140750441922748) (lf 140750441922748)) (node (lf 2007269) (lf 1004421477313478724) (lf 2007269) (lf 2007269)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 6420169582758764707864) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448465) (lf 9150449851752004452406) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 7305757411287486660628) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059465) (lf 927848735823216664) (lf 114908697059465) (lf 114908697059465)) (node (lf 11215908652483279650832) (lf 136349643374616) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 134154378182736) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 981891933365026870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 9298275991627431346204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 13288128575) (lf 1827031) (lf 1827031)) (lf 17249050817)) (node (node (lf 1269911) (lf 8264825971336519286800) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 7600878308063751618604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 1004423677142073424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204227498123) (lf 8043537104443686584344) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410953375891) (lf 7600923351756606799930) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007283) (lf 118758396592166) (lf 2007283) (lf 2007283))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 10134659219) (lf 10134659219)) (node (lf 16443220117) (lf 6862945485923151052828) (lf 16443220117) (lf 16443220117)) (node (lf 136904298930329) (lf 1135030259722092640) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926889558109) (lf 936852081955274808) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658900736126696652828) (lf 9150368779262130241576) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 9445746397715736690848) (lf 15570108511) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260681)) (node (node (lf 4362346521) (lf 6420241635954756255760) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 136350985551916) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 127552476479496) (lf 7449960523) (lf 7449960523)) (lf 3260743))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 8264916043329066860560) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519691862294538) (lf 8265123224305089069100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925323) (lf 8117504215927661133832) (lf 1925323) (lf 1925323))) (node (node (lf 756688309946753158) (lf 3383707) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564352149) (lf 12483166266) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 118758665027626) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 14161207443) (lf 14161207443)) (node (lf 134153036513428) (lf 9150341751067296202780) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398212635) (lf 122608700391487) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227422780) (lf 945870276460675128) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 972865490711117960) (lf 1116999922857476160) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685107373) (lf 8264961092519480180776) (lf 12685107373) (lf 12685107373)) (node (lf 942183) (lf 1004400584578973734) (lf 942183) (lf 942183)) (lf 3260685))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 819734304535265296) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 102266258800686) (lf 1810629) (lf 1810629)) (node (lf 7584211023) (lf 14764703756) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 837759150552727568) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443285653) (lf 8043708263219759530048) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 15570108472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220755) (lf 1134999476013858856) (lf 1220755) (lf 1220755)) (node (lf 1107989974220062870) (lf 100066027552796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7969930297422576746566) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 117659019165736) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 122608834625592) (lf 1990851) (lf 1990851)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 136349106503696) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 1008901981559586862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 103364025614356) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 7583686673) (lf 105563317338136) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 138552290541646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 120959567364166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838659603) (lf 927848737299611694) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 10469900316) (lf 67623924949035) (lf 67623924949035)) (node (lf 2072797) (lf 12819152934) (lf 2072797) (lf 2072797)) (lf 8658067569)) (node (node (lf 990879889489084564) (lf 1135030264486920288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1099000917913403462) (lf 7047274535) (lf 7047274535)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 127554691580040) (lf 8043483061248158040088) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026216531) (lf 12214730806) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 8117414150532183326740) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114359947894926) (lf 1008913529116033048) (lf 114359947894926) (lf 114359947894926)) (node (lf 12282388627) (lf 8265123213309972791320) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956297302) (lf 8265105228598277226574) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599003) (lf 127557845188696) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846101) (lf 13087752250) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 53332555800609) (lf 14966931530) (lf 53332555800609) (lf 53332555800609)) (lf 3162371)) (node (node (lf 1564823) (lf 6862891436130552741904) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 837764096207568940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 1004423677678944344) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 6715398548333900709904) (lf 10805780625) (lf 10805780625)) (node (lf 15772377291) (lf 9150593961442522431532) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 936830091722391564) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 4094009387) (lf 94568200896536) (lf 4094009387) (lf 4094009387)) (node (lf 16443400389) (lf 9150593969139103825978) (lf 16443400389) (lf 16443400389)) (node (lf 2007269) (lf 108863597101106) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 94568469331996) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 12818907144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598973) (lf 1098992666072973368) (lf 16980598973) (lf 16980598973))) (node (node (lf 3959644171) (lf 14362894422) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021021) (lf 7084387486198430908456) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 102264245534736) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806795) (lf 8265006131814288850990) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 801734195516096524) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 10939924496) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 9297942723055982067736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 9150548936441364922432) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 70926621122665) (lf 111063291478076) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876933) (lf 11544059948) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 846758098034458644) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105535) (lf 9002956978249003581520) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 136350717116456) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 122610042732600) (lf 1876069) (lf 1876069)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 8265105194513416765456) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 7084387493895012302902) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 115458653700116) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 878301993096364056) (lf 1187857) (lf 1187857)) (node (lf 4362444817) (lf 9150449835259330035736) (lf 4362444817) (lf 4362444817)) (node (lf 119311441649815) (lf 136353804124246) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 118760812511306) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282175639) (lf 107214061568046) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 14966734898) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 990895282853224596) (lf 5756068777307456864272) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 990902975072010314) (lf 15638257863) (lf 15638257863)) (lf 3309881))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 9297861658262689251352) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698602707) (lf 9298086854736732602422) (lf 14698602707) (lf 14698602707)) (node (lf 1675407238955417700) (lf 7969930269934786052116) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 16308920467) (lf 9298167903037351002136) (lf 16308920467) (lf 16308920467)) (node (lf 16711885015) (lf 9150593980134220103758) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 7674692302657953431590) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210760) (lf 1008913531397734458) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 9297933724652820332584) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095471648) (lf 14094426194) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 6346436645261274316816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 864785693971841068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 81372987424776) (lf 136355080093924) (lf 136355080093924)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 8264925050528321617936) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 9298276000423524368428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980467885) (lf 11408850956) (lf 16980467885) (lf 16980467885))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 11476787339) (lf 11476787339)) (node (lf 12684992683) (lf 8264916047727113371672) (lf 12684992683) (lf 12684992683)) (node (lf 16443482329) (lf 9298276008120105762874) (lf 16443482329) (lf 16443482329)) (node (lf 16712130803) (lf 12616958008) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243008891927830546) (lf 878307491728326696) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 93696104730989123407855638) (lf 9150359765465805717532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 122605478772748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 7674737350748855124028) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550643867) (lf 15033983072) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 9150422822457658785832) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3178845) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 864770300809052176) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 117659421818926) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 972880879511109644) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 5301985295) (lf 5301985295)) (node (lf 4362461229) (lf 819738702581776408) (lf 4362461229) (lf 4362461229)) (node (lf 48934106587207) (lf 1116998268758130752) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 127555966140476) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286293) (lf 981891932693938220) (lf 1286293) (lf 1286293)) (node (lf 35737953443865) (lf 7600923335263932383260) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 909808494965243924) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 9003056057440805912656) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 8265123222106065813544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908965) (lf 1004413780731969604) (lf 1908965) (lf 1908965)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 7046897705) (lf 1134986279256981520) (lf 7046897705) (lf 7046897705)) (node (lf 1513271052884099088) (lf 105565330604086) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 6936741465019331723284) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 10200834072) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834153) (lf 119856968712216) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061571222) (lf 136354072559706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 118761215164496) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 9298167905236374257692) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 13154902084) (lf 778319) (lf 778319)) (lf 8657838145)) (node (node (lf 1319055) (lf 6715299469142098378768) (lf 1319055) (lf 1319055)) (node (lf 178127595151426) (lf 6863008545114027376684) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577781959) (lf 1004418179583852624) (lf 16577781959) (lf 16577781959)) (lf 3440955))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 129204361732267) (lf 6862945483724127797272) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 1116992771199991862) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 11140530214) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 878301993364799516) (lf 3422773267) (lf 3422773267)) (node (lf 12685041813) (lf 6346436651858344083484) (lf 12685041813) (lf 12685041813)) (node (lf 16711950553) (lf 1008926170815397978) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 7674692309255023198258) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 1135014320964337722) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311917) (lf 95668786282536) (lf 68723839311917) (lf 68723839311917)) (node (lf 8302034753247350751392) (lf 14765514844) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178761)) (node (node (lf 4362346525) (lf 92368640737296) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 119858310889516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093864) (lf 103363220307976) (lf 136355080093864) (lf 136355080093864)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 6863008529720864587792) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 7600878309163263246382) (lf 1810635) (lf 1810635)) (node (lf 1876141) (lf 13288128524) (lf 1876141) (lf 1876141))) (node (node (lf 13624500363) (lf 774708755769425936) (lf 13624500363) (lf 13624500363)) (node (lf 3154468879) (lf 6862972505321892069400) (lf 3154468879) (lf 3154468879)) (node (lf 16443449493) (lf 123158187999296) (lf 16443449493) (lf 16443449493)) (node (lf 16577880279) (lf 13959299128) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876947) (lf 981891932425502760) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 783712104586002460) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 122608700391436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 8117540273311982485564) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 864783494948585512) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1004418177570586674) (lf 1892515) (lf 1892515)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 117657408552976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858267791) (lf 136351119769646) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211025) (lf 91269397528596) (lf 7584211025) (lf 7584211025))) (node (node (lf 11745239183) (lf 89619862257680) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 102264782405656) (lf 3154452497) (lf 3154452497)) (node (lf 48934106488855) (lf 119860592590926) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445145505848) (lf 111063962566726) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910023) (lf 878304193596047406) (lf 1677910023) (lf 1677910023)) (node (lf 11511308765289750265880) (lf 113260167282716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980386013) (lf 1004418175557320724) (lf 16980386013) (lf 16980386013)) (lf 1958079)) (node (node (lf 103914654638229) (lf 1135026965952036954) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 9298167911833444024360) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 990899676537126980) (lf 1876165) (lf 1876165)) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 11342758024) (lf 6715317487938654404632) (lf 11342758024) (lf 11342758024)) (node (lf 123709085573265) (lf 9298023804341949300790) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 7453331363877431509012) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817673) (lf 963859940656201752) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266907) (lf 118761349382226) (lf 8255266907) (lf 8255266907))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 6420241649148895789096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 13289119814) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 1269903) (lf 684626315713904656) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 7896026213243641315372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1099000918584492112) (lf 1908841) (lf 1908841)) (lf 3326269))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082649227) (lf 8264898033328603856920) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 8265006138411358617658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 127554489745446) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 12617924756) (lf 7084306414808068325404) (lf 12617924756) (lf 12617924756)) (node (lf 1117015867454570648) (lf 9298276029010826690656) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727329235005) (lf 972880879511109688) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7969714099905612644488) (lf 1008911880586788928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559227) (lf 9297942731852075089960) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 15571083368) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 6509830169) (lf 6715389541134645952528) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 138550008840236) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 936823494652919816) (lf 8255266891) (lf 8255266891)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p29419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc40b4725911e1c9242ac8890e49214e446872490a3222c392484f910a1c922c6c8510b191eae427858c8f5321542c647a590a616320e8c7a903a11e2e3d581d08ee71e940e840b98f1602e2006c77300191db63b6800c8ecf1d9c006434b874a0d2a1a6c3a50699143e2a9850e898b155426244c78aaa131a264c555099110f62ab843c88070f2420144078792101a236c3cb08d915b62a8856c8ad715442b54ff1840a3fc27f0c3ad1fc10f0610c83c09fb7088c7ed4fb58aba3ed27e9c3ad1fa53e7e1018f9ea01708547d24f9b8cc23e6a7b9c3c51ee53df602c8f7c9f0f0e947c34779878e1de27c6c55b1f190ab61d882ac85670ec415944498abe1122141c22505050a1e1128286850b089414245178ab6145a20bc3d1082d110e2af84428883157c22044478abe111a191c3af06450c9e1d7832686530ebc1944365875a0d921afc3ad06bd0d761d6835c8487088c121423f844608fa122c22304890a2611282889e87025c7a1447f87a611fa11ec22304790fe61e783f889b7157426d44d98aba136226bc55d09ad0c861d78320864b0ebc1924f4581863d1217ac22705e90a2e112828a87ef0f3c1fb43f3879e0fca1fac3cf07e9134e2ae84d289ab157426a43bd87560ef21ddc3ab077515e62ac85788a3f156c28f451b8ab6146a28cc55b0a3114762ad851c8aef15642bb45758ab215d22bdc5590af50fee1e783fa9f8708947e14f6f8aba3dba7bac3af1ee94026074805b0481401e0b69005908a1e664388798855f08f412185d5055d209e42588268f8f21c43e35003841e03a2800c66d07be3ffe3fa88669ffb03c41ee4ffb8f26219a7fcc5d90ba21b321fdc0630bb60fea7fbc2270dd21b8c17a4ff5818e030c0154ff38b3a007c1204ff18aa21d5c2b64fef85960b3451b4fd19fde3f4453d832d17093f4619b8fd09fdf2b1c62b833117353fb60fb836b1fd7062c0dc4fe9834202ec0f74fe78b6e17d27f2c1f9109a06e43d1c7ed0f453f8e107817c9fc31ba41af45718aa215c27d6c3af029e0c82559c84510df21c44374a7595663eb453c832f14e93eb619d833517052ace19e833306722aca5c5c5d10be10f761e2803902323eb41ee4a8397162a0a7eac3d3079a12ba5f4cbe9167a2ccc1b48b1698bb06540e24be99faa2fc41b58be886c30eb41b04ba183a607740be4b8b97420cdc1968b8a97432e841988c5c9573076c0f4817c95072ae4541832b159d3f7e7ec8fda9fbb0bd4015827f033e0d8a7edc05704853f662ec85d50e810b8611082e09faf081c0be4c33858e30ca7eac36f06ea320a7e9c6e906c13f4655a832b158d1dfe41f877e9f9f00ec0bc80849f9b0c9c0a7815701093f2e1e785cf07ed3f2611185d1047d0e3e104838f0a9a3f121b1c3ad06c53f1e1d686e906c53f160cb81ca9f87184c04f82889f83082407342b187620ac27dfc3ab04160eea7dec5b30bd13eee1568fb98c6e18cc2d644eb896e13aa7dbc4e309c233721e0c76307813ed60a884d69f67074c0ee817e8feb20fc3fa4fb183a607740c24793907e1e4a7d7c33d0cd93eb63fb87958fc21e527d5c5990b361bd27a5c5db1e953ea62db85d11f253e9e3b18219077d3e9605f80e69f471d741df4fa18e960eda7cfc5510ea6114c2b74f9d9f261d643a041878ec6061a3dec09504e103ae43b87bc81cb03ac0eb80e48afb0b0416b8a12830f156410c857c8307060c0ea81869f37043423f4317874e0c5a7ccc6d50fe10f6e01983da8f73221c3dc4f9790861e7e43f879e9f2b05440c2408989ca02227c9c6e50dc616b2120c22304813d2e1118f4a9f230eac3b083c09f1f0eac1e044458abe032c2224f8d8dd611d428d4f8b817e03927c4c7e91093212c4244f878dc206441a54f858d021c727c1c0bf039f085407041cd839a074c0e74f8181e2046a3bcc5c900a20fb236ac8790ef11b4636a87290da1380612c8e009eff208c443879687af0f141eb4f7d8b2a163c1fb4f7b819e02021efc3c507bd3de610881808f23081c0c0476f8fe61dbc3c8811a9eef1dbc432866e9eeb1a9c0ad832482ef05dc0b981ee9ee716d401c83de9ee303cc08d4f6f8d4e056c26b4f6d83f207442b687a5110e21027b5c8590f211e9e0e8883110fe1e9a7b4c6c10d8a1d027b3c1430d2205bc35f8f658f36212c439486d83ae07541588737064d02261d381410d260c6435f87c5110e21b2043c089001e021a7b1c5590af93d862f786c38d861b243a04f5b800600047ad40ff81fe03f40f744458c7211127afc3b1055d3d762af863908913d6e32482e09007053c0be47b38abe11123bac7750f651ffe41f87fe8ff321dc40147698ed21fe23dac8770f693d660a881ee8fa31dd43e84f578f9a0cfa40ec76f10393d562e283ea90af17a43b5c76b10ad1efe3b787be8ff71dac3fd480b900e21ac40d47b78ee21eda155c3b105551dc63b8880a9ea71d3435e47ad90ee1eb27a8c15502b200aa7a7c15702a600aa7a6c14d029600aa1dfc3ab077d3d2e03182429e931f4c443887a9e8f01cc03c802a9e8b1cbc3958275055d3d0e11182a505053d06396872b079e0f442244f3f8b621ad433442f18446166c1788244915b3cfc4c288ad058e250279fcf3f129e0b0c4604f3f858a0b6c4504f3d80b6017c0f74f3b858a0b6c50d43d9878a0f6279cc205076d) (ReplayFast.packedGroup 6 0x14a4814510f84d633945a481ff20d221043e9906119110c6619a81410d260c62885cad918173edc66541a59f0643b405f872b056208548738c0b034a0eea708c1b1036638420d2c3ab042a1cb408383d300ae1c9c394822507260dfc1c881a5221601dc01585352165442e02b8085002244220d2c10700ae442c0428011051206942cc85a103de090c0ad847ea217041c02b910f03de05440a7847f0b363f6a605cf8321da02fc39582b100ae1cb43938729042a439c87183ab221601dc1dd839306fe0e448868057221e07bc0a78fdb163316642c7862296232c44605852516312c4629185291621443e04d8289034a16640849037048544367e182250a3e026c0ce82890b4600aa885c72b0562015c873808500220eec1bf8391221318241445107a1f62e9a882c15b09b541460ff9050a207148c53751018db640a287fc1ff02dd43f687d8ccf09ca2b5287dc4df09c22b7287cc6910d7943de0a090e8a1eb0e4c7df410b83260712083c10b020e07ba879c03d010943c623784d2a1df072c7e28195051143b610a8f8ea1d7004400c8084a1d31d3c0ff84e520a1439e7af90e58e563e3a871c39520fd41362a4904d218a00aa870c44d1989437e31c80cb088d437652390dd19c14076062901ca16f052485b50dd88a633720dfc1bf01fd436e3ea87e4a1b3182414345f999ba291c2278cc48bef17dc2c785f8a1af031c11c82b0825f0484097802aa1ab11bc26b50d38aa213840a18f810ae14346023822ca17318e485c50cf855643360f28328a197184414450c98db61c1a850d0a10371431e01d8080902310ec4088846a18b064c09281c6a187056c26c50c182a213627ddc56d1f761c1285fc231209140a63a49028a17b3fd415850bb87a60f4428c50b981960ac285bc695062d42d62228fc31fd142ce20881a10a3942c68588185030604bc7a650b180ea01ec7a68fa1005542ae20490aa90271e2c40950af82921a5479c50ad833a07ba855c7270e561474854c1df0f65429e7c790a58e521cac84950a3910606ea850c7a10fb1427e3b1853d0af540c60c586dd206206ea84ec5331fbd426e2d983dea13309d47af5097874a1f4c3b9834b02760b7c192509583be1472848c22f055a0aac39b9090a12708bc158909183ca0c9a847c5db00c60fe23dfc3810f7d42361398fe981963fa2845c0a70f121fda844c76b0fe1421e03382290bbe099a842c03b1ece00aa841cfbb0ad9419605d80e6906320c442150338f421fa23dfd03304e60efc0e981d720c91db641188410ae104fe0c981951e8d04f609f813d05c21efc3b6505f8316417a840c193032a00aa82fc37320bd41fe10a8fa2a0fb06640e541718ae240140b8507b8d3e1d0283cc62f0875196e32d8740a0ef082c7e250758e560ac2839c7e920e321242b85067832e419a837c059010141b60fa906920d70dcc81e50698a521d242b7503384e61c9c395836303be40ca833c27320cb40cc831c73306c541860c5905f8dba0d3282ec60905093d662ae8f58a0b71c1c82cc8650fc9415e23b802aa0ab13cc7ca50538ec63d52828c571200a05ba827c7270e56147428d8fc308ee3fd47af504d826a071a7e6c7531f9a3e7a825c0670452098a2a1c75b0a864032824c2ab056218cc144504783ca05f2822c07901c93fbe1db8fef02dd410e7a78326a08302dc21e503f8de6147a81ec6dd0a521d247e6503b80fa40e610780e0a06f053c1925035817e40ce1398f5ea0631c1c441c7a3110540be0a78326a05b015c120502b850e0d92814cfcd0add409e2e88240a04b173c22050238e3212ca810c207203f04ac0e3501d881a028280dc409088940660d186f30a39405e06080e6a02b02fc7af50139f1215ba808c18b0375403e7ff83d6a01b085c230857a9fdf1e6c3f44fe98c723d7a7efc4f90af13f7636d850e9f9b1c1c7ddc86510853ea61d583c09f4304840c04f85909e21027c0c77310813db61058f8e9ecf014c02a81ee9eab08447c74f3983a2214a541c5b5200129d63a4888f8a5215b2446c7db1099222e1138fdc911315447b642af84460aba443c3af1f9922161d88fba90ff088c7ef487d89c63d9a044c335011121e61648fee90ef156c7f4487194ea2a0a2bec2d90af921b61118fa890d70e8c7d043db878a0f6a3dec6010f7921760ec886c90970f1c7aa483f80723e023f6c7591f0909c610f82708adf15442b743e7878e0f9a1f6c3c707d90c661d38318845b0874116422b843a08aa202c3c908090c6e1d3831a86930e941a442a387520a8a171c22105c51fae1d18f38876f0e8c1db446b80720f621e5c3cb08d50fa61e383e887d70f1c1f543ef878e0fba234c3cb08d114362a9850c8a23154c288443b8aae10ea3c5c7ed0f151f863f687ea8fb71fb43ed47cb8fda1f2a3cec7ed0f39074642581d08f43212c3d0479b90961e6a006c7e100191f7e3f087de8f131f843c447818fc21e023e1c7e10f8520ee41f883a903f20fc40f485b90ba216a408c85d10212096438882490cb21fc43e483190fe20c23eac87f0fa9213e443884e8ee7221c3b9482f910e20ba411c8871045203e443880e8fa7221c3e947c5910e1f1242cc85910c920e642c8838900f21ac40347bb90d61eea3c2c86b0f0902e643c80b8905b21e4416481590f220523d5c8770f551d9e43b8766902f)) (q (ReplayFast.packedGroup 6 0x11fa8dec6090c4546e68dc8d28a2af140c8ab51bb806e0f7c3f787f91abe35c28dcc493094e35fc6ad8d791ae2359c2d9803707be140c3f7881722ae0bec6a7476f8ede0f628dbc5590aba057c830c68909fd2d3e665844d199920d602885c907d520ce2818b428fb7156c2af842d0a062d3a287c04d0ecd003632487950b6a0f1441f80f10cde19b40f9818d0c9a0b8c17085270a1e0dcc0a08833106a1f1c3ed878b0632003483051698ab215742ad84e322d146d60a181ff09c21d24803856ca3671aac27f51b181da0f728d7c0470ecd46b62ae855f233546ae05487871ed604728d4c55b0abe462e04f8613082d2b8e0798ae18072462c7b944c18986130421b84351e7102d62ac855f15c102ce05980b50ecd2b8657084df15c5416682c870295df15742ad919c95d70c9419382e915cf08dc2d64a6794ce2bbc573852915d52bbe292852715dd469e235918ba3161fda8d2cf8f1959302e35585590aba139460551a380ae02128d0c29d0455467e081847ea33b0f4c7cd519b80b20fd2384c7490e11466637981a306c5440e1bc83731579193632686dd05c5422611182609fa70e2c7e943c187822cfa533ca67220629a22f3d0890bcd465e2d986b904a217a28cac75f201945662d89158a3270144115481f8b1211b23e0d157103e1f0286dd0610e96436c1db5191a2ea16328c5c7950231460e3539104a2ef0dcc337516581221af28abc0fb0c9e11b23d4d16710a502463f0887480970b8c3e187a8801b0874048804b001945368ab87b0a0e3161c1704d8182c60f726bdc08104bd35de2db85ee9ad31ad43364d638c8a19b26afc08f0a06101a6abc59b0489351e2e28d198c82179a687c4850da502ae0478404808702ac6a391651abe010c6bd873f03d6076468c80371a1e355a6a6c2b9059e30c2693c5c50bcd02ae05580431a8e459439f81eb03b235ec6af8d571a32343e211841d088e35a46b1842d149b039c32080d9149902ae1ea80431a8e0ebc1d880ab2286015c1238245230635ec2e083df0fee1fc43ca876b0bce19046b484251aee34646878d271a9a4532687cd5122ca357c8a1824722961ad46c0917723252a8616382db18591dee16382db154102ae1ea80431a8e45948c18d7b1abe343c02482590ef5010e6a383af07623f242e8825d048e091402180ab1a1e3544693907102c63534037877d1ed604626aac167023128b60798118815702ac3328d47075e0ec42e8824500863f24123825d03ce1cbc0ec873b1a1e35445168d57093a06143678d730d6e05a456e4a2d9a1e16d48c8877b87be1fdc3c0918b00d902ae05584a71b0102ae6ab83af1a8e0ec47e4825d232217441228043048e0eb40f581d90756343c6a88d8101c2462c68c806d0ef61e1417e8d55076a0a5451680ab14060dcc3108a3aa3270bf46aa51918066343a8c7cc57066a328a8c6c5a1051535be36385ee9a9b03c40798d4d22aa35ba8c5c0d51a31462637f837c9f3300cc1ef8f9900d9461e14c860905151ff67bb87fca30b096c01987f70fe21e043b5806f066a3ef25ecc33506762f628c1cd7b0b66355a8c0cb5f05862d928bfc30906020eb41d7917d82020bd28bdc14321f245e67b2816ca2ef45946af83af0756450c123914b076a1ae46b98179158e0cd462b517590b219b28b9c04900dd45c624f86d2a2df0234053516d8c26027c145516b8c021012838c0311a4d1f2683887c8a2d3139467851678aae02dc0e849d793ae0cbc4ec5165875e0ec48b1c5db00c609128b0c16900dd457e02c83f8a2bb02543008406a2b7023c05451598d6619b28abc7f507bd45561d683af22a7043433082f4a2a332dc19a8c5aa29f2fc41968be29ff70eb41d8905c9f5f19240788ffb05c21f04075879310c23ebc08c4ffb86620ccc08c8ffb0cd945360d7811a87db171402483eca29717147de51498b9e0fe28a3c6490cd945160988180a2870ebc1d8914180ae08f287bc4e321ed44fe1d286dd109d44f63e287e2a27744ec89e8cc108a2290a89ec453089a28f289dca451986113c66d5139844a088c156465b8cbe196a89bc6dd0e0d44d6177810f0caa0c1284cc02b1fea4262899cf5f056209dc11985aca2631ca426c512f83ae1eca83cc0b720f1204610180b1102215c2896c209039544ae10883baa253011c019806f1f320f62893c1a30de6146a340c7590d021b3a7ddc7491f7544963af86cea24702ec05e802aa24301dc038802aa23f062c88ec6dd0695446e3a485230add446629e8578a22f08547c8510f86f609b4830510d8a5206ea87bc1430d22131a873c37320c20c643e387d6a1c308541dd505785be1994183503186e640c267fc37f077533e66fa82591d4d1f2e3e5884c991f3d3c01582e706492bd61758360938b33748708ce0878311345a341a5a1c602fc10a83ab20163e0c225806721ce0694853903b1f1e0f041dd87430e4e1cb43b0836707260dfc1c889c515ea337c56f8b5518d52bd62258af5168a40ec0338a6508962d545934af5a076019c57a8c8518a22afc5aac33521ed2bd613586dd20c21f4c43d87070a5214842938cd31f8601e40398225221a14741e9810701363d1a4e2c07900e609ac1128af5191e33fc5aa89c50dba41843e9887b0e0e14842938cf9221a42cc82b4af5a21e2b0c5368af5222b1b74889c1f92223) (ReplayFast.packedGroup 6 0x200622e87db81821e9e10a80e68f4b1a24368479d831a1e723d1c1f903711e760fc81ba8ee31d3c87c476d8c920b82286c5590ab6334c5a1852919b112fe3a781ff0eda43da059c0b503b6078c2ef87710166123c25f8d231bc201a40888427038e177c0348de7035e156c286841910663732286cdd90fb610746e644bf8166123c25f850d084e378a286c0b3094e177c05a80b3096e0fec07984a10bbe0fec06980b5016612fc692850d02ce36c2286c03502321e3420e84230ed237446ee842d07cd12fe05a80b3097e12dc290855d03b6078c2868b41094e071a286c4b70ab215742ad8cc90a4a332a25fc0b3091e35c2059c5df016610da200c817079502ce6ad80b308022bbc25f80f31ae112fe2d983dc880302cc6ad85b307ba03b40bf80f301e2367a0bfc55d0ab6045632a847e8167352405980571ab61dc405a85b300720f7c3f8876b0aba156c08a865508fe004c6ba815f18160214123914a822b1dc46ba80b5022a12dc6b841158ab21574665855d09ca1a2466740b38ee202cc6ba816702ca344a059c1110ee2076c0f4817f016a356c2d9803907be1fdc3c087950fde15642ae855b0abe2b5456b8ad315b2235c3ce87a3016603cc6f0868921f502ce1f283c7022a02cc3b381f9031a100425f8d1504b245ca25fc54f097e12dc68487a70a191e8e2ad855d0caa46c423f479d822215742ad85210a4a12ac08a865501da11fa3b8c49b1ab61dc42d985df1a3a01a401a80f307be1fdc3ca811b092e34740d78d788ee312146b846af8a0614ba2fec503103e357a05ac55d0abe02d22fcc6ab0b17057c27f456981e635522b3cf5f048914162ac855d02222ae427f44c58ab2157483044bd8f5a1dda069c55d0abe034a21bc0691a3910d63c08800880f015c87943fb9a2e01a603491a9083a101c1fd8d4a880f00dc6ad43fb883635b420e8d7f1ab60fec84d43ff836602a21fdc7f70f120a4406c916e87931e8c39241458c8e19b2037c7f70f1245ba034c1450cca01a40378d7f0e5a1ce421a84990d9607b42ac81db0abe109407385f91ad9051e2168834828b01a403784a51b0903de2e3804704a608aa069c5c70b8a02d66a483fb1ac101be0348d3900de109469e842d1a7a35fc0f681db0abe2932037c06900de00dc6bf85b307be34d4034855f0aba0fec69587f10ed6159c2128d3d049a3462037c4271a6501a66bf855d03b6078c2a7855f237201a46a18d391a06071c6a283c9011e16c405a8d33006e0f7c3f787f70fe21eb43fc87810f121dac25984dd0ace0ffc203858b0bfa17fc07b8d3507f646b46958d0d008e034c12987671f7a01bc11681450d5a1ad435784bd02d903de6a28d431a6616c401b83df0fde1fe404781db03c6071c26e83ff080e17fc2fe858b0b12100c1e4855d0ab610dc0a38cc90b6200dc1ef87ef07ca03dc3b3414788ca12c207bc1470b6200dc1ef87f310722164681855d0a9e156c69f83d31f3634b407b84c50d2219b2262c4c7105220943c58851035615a429643ff8ace16c401b83df0fe621643f787690792340c2ae854f0ab6140c2828d3f07a63e6c69682210c92451c35686af0f5617f41ff8853104e1dc426284c7009e0faa3b8c5590aba157c67385251699159e2ae855f0b8e171469583fb1a6902d66a28d7f0e5a156439c80b51a821b2c35980e381c62d242928cdc81c7156c66b40b5890634fc281842303da076c2ad8d3d016a34d48d680e31a1902d62ad855f085a32fa034d1b91af201a42b38771093a124439687390d9602d42ad8de10a06335a3b8cd79237201a42b384911afe12743b886b31bc2140c0f681db0ab6157c65f879d1b8a46b468a84231bb2038e07180d714811e7621684231bb11dc62ac855b1bd237942818cd30aba156c26f8cc88cd333bc6b18de88acf35fc6e986690ace1ad46d446698e5a1ce43664567816a12746e640b58ab215742ad8cd719ba333c87d852502562d22034cd79016a356c0348d671afe16cc24391ba80d302d403484871ae101a60348d668acb204c21d40d3806e06ac06980a48a0f112c21444bd8f3a1c92034d1b91b0a162405a8d5b006e35fc2d983df0fe62164034866d02f215642ae91b280d335e405a8d5b006e35fc2d983df0a06023c3f8876b0fe621643fb87890ab2156c6888cd300d210d635a8d5280d316242c2866919ae17a427d852915ae01a4052400b8a060f246af88090ee220743d2800b08d90ca609884fe816b35e48dc8d7f0e5a1ce43658b511b6e37046de86b3086a362405a8d8903d2157439c855b137a12a47cd8d97065231c41868da4816b171c10e86b30b620f242818dbb233e02d43229190886b37046de86b31a0e15742af83fb1b6a15642ae854f0ab6157c6628cdd19ae333c21b84350ace15942838505097e12f479c4b518e7246e439686cb1af235fc6748b5119df1ad43598dae96a333bc5a84ce99afe363c2e385c519d1363e6bf8de90e721cb43658b511ac71ae46d94cef8b66161c2e385c519d200dc8004ce98aba157c6c783fb1b8d2d4601b85b3078a15742ad8d631ba637a41ef87ef0ff246fc25483d31f36368c11087ab19ae02d62ac855d0abe0ffc6778ce90a4a13845a8812b0169467e2ae855b233d46fe2ae855b0b1219146af919f1bc9358e01b85b307be1fcc42c84a90b6615742ad81031ac6))) (q (q (ReplayFast.packedGroup 6 0x328c5aa8c56a0e72a5c2db85bd0e561cdc36691e10b6e01f45f59255249a440430d842517f21d5403391b317fa13940b8911f20e604441b381cd161d49565fc9251889a441431c8bf2a49b16f42db872b0e6e1b34926505182824142926d24d17f944068808260a49b47845f5924d0c362fe4839c1f723662ffc27291b906f241ca926d105017e3f0458751e1a4a2493492491e1249a2fea929c2e51fa54946926924923be2fba927cedb04b237e218bc141062d40460fc836f2021493692491df20cd404e3ab90130fd5492e3a79132a49316dc13452478d221322899c1ff0f91430e3a985709f9b05040b64bd18a7e15e23e4c31909ca1f22504cd4d218628247e68bee96d72dac8e6913317de0af45e85245a3ca490e8828bfa950f2a3454382c5153149060ac8244a47f2b6c91ec2d1158d48ee8c881eea47332841968c66a46f03fc0ae5235a1da4792919c693066a1afa8f7c2d1089a47bc31c8c98a3771d4c4238570a36304240f74f659eca05ba880d1b12376440411791a8a46311bc27f522f858a2f3a916cbcb06762a1a8d8c33b236148ae0b78f650d7948a60ad8326a44f0dfc824522580360202911d1cf152d3f7e29e8fdea4430a9c12f521f9f5244ea90ecfa908c5486e8e79218a32717248c95219952e2fea601cc031bc9485e0fb921586f221aa909d06717f52dae8e6913316d5484610b846101cd428e0c690a32191483e39590ec879315441e48d42a41b0e940c586dd238d476e22791118dba4442830d1db16cd2d7e8348b5f16d6282415f8bd09b3f21e48308b6b1b3e2822905c3f7018e0aaa6d8d1e300c636c2904c37f051133d62708cf4a40f328c1688ce0a32f172402891970455481627f848109b5480e6508c67065a2b6a900c2d105a628e28ffc19b1e8d47f61a78304a3f71d447f751f9864a09128fbcc4b057229526a6cd4d05a20b4c15d8a12a3eb017c1214df384aa09246f94fef83fa3fba8ecc29d1c81473e8ec91cea3e700f404051f180aa136a8ebc1ff1a9541a68eb82d305760b344f84879a0d221e416882d313e947968f291ef85a20aec61651ed88c2336a8e6d1cd05a20aec1668b74a3d747ac5d682b5187947ae15d82cd16ed477e8ef91e985a2479e1668b9aa3cb30f415b8ca0a39b47345cf82b716f5478e03182409bfb37cc1268dfca3c30b245d651df975a0b2465051dd99c2139466d51db85a627da89ec75103fa44f2048c3b701221afa8ecc2d305a228ca8c8c1df23220aaa8ebd1d713f20ad450c51d785720b2c5bd51d593be0ae455544cf80c2133c1fc51d3948a0ae461e51d1975a0b2c52251cf948a0b3c6504d4d9a9a28dc15b8a18a39b0b2415a8c30a0d341a443c89f8a39714d423784a881ef00c407b503d8a5240f42b651c981b238928e3c69302823ce28e2ce2101aa37e28e0c74f03fe13942b84c0389ca138c6014de59536303c2708c0496bf2d7c16082d913f92d7e4f782c716bd2a761029072952f2d345024a8b8022379252dc9d315162a7452d91c1152d470e5b382d91409470636e8d06a37f13cc86051bba18601f454682c5150d46e65fe833b17d544f618c913d076d46ce5a68a8f00fa28128d8cbf1058a0cb45e9822f17c546a61978a88a203440403e8a9aa32f1ec43ff8778a3230d5404d9048a2f70d54144511f83fa447a8b3c9d305b229c2879d0f31409401e8038570a28f2a3416d89d2a26744cc16282d716bd44ce5b282c11795447e2729072a21b07940704f899fe23e243f550738eae41cc3f5510597d60b145e6510197e243ee16d8a0a9f0b1b847c250f3858e2f32869c2c717a5430e86182c7058a280a861cbcb05b627f2856c131061142ae0ad822f064d427e117902e8f0b1e143d750998d261afa7e5c0591f9541a616782cb173d41868308a0305ae27ba833cbeb05ae2d9a830c2d905b62d9282acab30ae1400605f8da490b702fc1554847908e216c3214fcd85862f427cdceb90d6a3a5a6f3c2a70c75379600c80809bc7074c0ef80e081ef011c07b84bd00d9377610481c49ba319045fd4dc180b20fda6d8c6391989179e2f383de9b4b08240704da381e21db26cfc2d517dd365e1608bfa9b0316cc6c04d8f89c645ea6c4d139213135a67dc913282e307fc0b84d6383fe434a6aac5b11ad1352e29191009023113c4084d4383f2443243fd14310fd333e2e58cce91bf07e446f479d8a4a1e7225fc4df097d35062e391969a7300dc1ef4d3589f64512605c3a922cd0e361c6906681131d3c044415782ae302a470c6a711c134ce1b9911e9a5b086484f4d2b83f241a23dec21320a9087e10f87bc8fd71d5c3f5482988b620a2692c1d303be039a691c5b307b5345667c82571bf9344e20680c50885343635390c29a13172c2e687409a0f14a47e643178d260c5a520ccd31482113c65f4d038332146a677c06107e933a60ee81d5038d333e30185b70b5933162e983f698e301740f74c0b846a0c9a5a8c209017a07ba5a6c2d305b62faa56bc5c704552ae62af80c103dd29360fe816c939f088c1e785db1f252386882815b090a136246fc5250ad9235e46f88e10b5920d60fb820103fa273a3b8c4df0ee120ce31885ac905314cc2048827a15615ec0e981d70a3a1ccc3d9443d81621144313843c8ec708643b18578903f083c43b91210ab642b2409c7611ea9) (ReplayFast.packedGroup 6 0x40ec54743e5926a20441f24935887a18cc31b863907921cdc1f284dd126a2a5c26485ad08e22a4e26b84d302b20fda1f2c43d07ca0f2454b925515252a565f5832d17b52a4e26486330c6e1cac3128737126616b433b86cd1523177c92b4a8987a60f3c26943e587ca10f43a989390c6e0f245ed92510bde2ff493b913293ff2f648a749d38282498c89980f781ee42621f2c1ff0ea610f449c82470c6618dc31c83c90c4a1cdc1178beb126624bc5f991b924a22d345fe83a3223e16b4322922907ca2fd2412c2e905ca3ee401290488a13089c1e986610b5912fe1de8f8f211207540eb90e909b60f4c23885ac887b18e47bb843d097e2fe43958f550ea62a3c284881189c22fd2284c93908f615447c881f10ae221045ed872b077a18941ca837f17ea2ffc5f28695227d12fe25f8bf8898f1b740c58f38897f10f431c89391eee11ec3958f550c4a15443a984bf180a2a6c6008de517c6050c0ff83a70d2a15c44228841104a213c26384650a1243b450545098aa21ccc31280b110221dcc1fe850b0312147c60444bf834a1d4c21e863912723ddc23d872b1eaa12fc2a887330c4a2a4454489d315260e9c0a48693040602c426f85711022211442083fd104a213c3b984c70a160624232851f152912fe3a9843d0c7224e47bb847b0e563d5460181ff0ae2211443783bd1f1e074c85b81ff0ae221242a887330c4a2f745ef89ff097e1a44408846507fa147c5f0850910a60e941bf8bd688f7429c117885c887b18e449c8f770e563d54319863707921cdc855843d222e3e440f881d503ae082c1de90e917f21d4c23d50e987ee0064118922688f7154426c84db09ba0f4c2b8892f17e62a3c5ed8a05161e21042d683a7028202c423d8773031a2fda21ecbfd0c7210f47bbcbf9089a2fca21ecbf91eee1cdc49c90ab0e563d5431c8a8f21da13943a681ff0ae22114420886f101e10f485bc335210f44cc5aa9087213110f64ff843d17b93dde7bb8bf8a0cf0e541de4f77896a0a6c49c8247232e1d3439b90ab0e563d54547913317b5345617483248efb1a540a487330e6e20943e390b68df70ba481b43e593de2114437884109ca154434883e521f21afc427877d0b621bec7bb493997f6419c0d28d14926b0f4c1e7893909a6138449a44c9844a088c42d43e583fe27bc42288250f3213943488143099243a40b683e5006201b2940cf5109b142de26390b708ca0b7c331527f88e23ed268ad1c317f533e668a825519f149f629c851ca4f730b41678a14a4f3025c143526583ba136a808c79f2021493e36d818d0e0a220e44181b8a3b70ddc54e43498dba0d228c0c377067621aa88fc33b223d402680484fea2f30a1c04b80e0a2cf120c26d500988de460a5e5d02d2011284e12c824b1cfd280e8bc86bc93fb0d3c14249ef89ca0b263a78570856b2f2c4f789fd05920ad450949fd94060af44fe49ef979627bc4f882b713e92f2e8b382cb05aa0afc5e55167a3020b3c15c8b74a1070b947ba507383e61d1429484e50e13420c38443c9879241cc3958f5494b749945dd43c994b6493c83985b70b7a1cac54c925f15e243b4395862513be47541658a8123660ef47d48ab706ce0dfc1ca839315da0e9c3498ac115e629ac3a7818b0dba028c1e44a5ba0e61cac7aa924f20e616dc2de85930e5643b48b3826904c20ef47d4805701020d9c1bf83950726004c01d8a5b060a0aec16982f5236627528b3d167059a0b4c4e84c6d944e31b463c8c5323b62ca207bc0f7200d49de8258b549fcb3f942b7526fa3ee304a934d26f18193a2e74582911c55499652882cb18193e5e7cb856c87db01241f6843500d9493e8398fa924ca057c83985b70b7a164c395924f24d20ef4134826100ae0204009803b24eb0dfc939c2f5060949a62db926924ca493c5fd8261045e474a938ce1905223a02937ca510572311a927d26524d2057c2db8b5f010e18e4231913b249e2eb2934d26924ca470e8e19061859a4182936c059088549a62db85bd24ca49a492f91e0a4d70aec1698a1aa4d3499492490730b6e3ea4033926921e618e489d926b05a62fe45aa8bdaa4d7288c5aa8a42a4d3098411790f3a1e6499e15d82d31429281e50382d3058e2f3a503ca170576281a932c72b21da41ca931c1410e9a2d5487f86410f3621cc84c526185a6290a8f0ca4705a62ff2839d1e120e6477c5fd525d8a6615d28f3c1d30a3547868f0907324ba479c8e7807d15b5479e8f385b70b7a497e39b872b0d99479e92e925f059e0adc83991e7187a47748808a44a3cf497c92e907323ce0b3c52251e7a4c202fc90891e698ef0cec1968c76a3cf498492e925f20e6479c8f0524d852a38928f3c0bf00ce16f49268ce10676479c633814116aa47ec22583751f822d1a8f3c33b0e661cac639814123f60d9c1bb837519fa479c5a95261a4be497415b90731879497e8398ca0a4bb41cc5fd4f7f9efe05ba92dc52906f23e228f3c54b0e3941ce8f382d120e6419a8f3d07323ce419a92cc44d24af07fc8dd52238a7a15d27b2c141066a3d9484c5073a44641cc2c8858f08be18ec880c0bf2421117e10b80c108be039a839d073239e41cc168910123de327a880d07305a2327c8f090730b6e16f439587370d9a01f40339100a49b16dc8d9c22f04c144068f282d10b6e09841178ac705a2)) (q (ReplayFast.packedGroup 6 0x1cf408291b099eb09e40504c49833e47fa622c755076d310e3a883b695cb2ce463f837319692b26346871c955b0db45964aa7954e2ab4621927f09be2b92556caa7189233d45564aa7988a310c93f84df15920b145534c4389ca138c6214c4598922ab42708c44a527030422140918ea20242032c0bd00c9454655b832f159931de63b9150a52311cc26b5283a5063284670833b15b54a1e10281f903fe298a941d283250e0cd41968ca282af055c6474e6f82c639ba947c2171ec54a3668690fca51716e46f252898b7637922e9c5d307e544360ea910c955b2ab457850118b1e4042943cc57250b0b1460e4acf99722cec1b98c80955b2b3c1628aaca5072b1c940c2c51545209639b882498570b14615527f95da2aa4565482589b620941e9883295530b14554510b95b20cec66e50fda1fa442a93dc1430282318a7c3ca8925011df67c3877d0fad33b656581f3167132be32b8cec988b31141628cae995b421c64f4c43995a310a937c99d132e137c4c75087a10e336a934c7510eaa3382930cb47247b0b1458e523b889603928f4cc3f058a33828f0c5b71bc9476e39f87330e7a1cac6848de52023164431d44798e661cdc2d3866308f200aa67dc73f0e661cf43959010989333ec65982c51891421e1628c3a995b33cc1628cac898f421c26384bf07ca1cac7aa8878a3a31cfc39e82a7055248ea8e1d1c323a144460078011019942fe02e83f6a10f131c1f2872b21da477a830c0bf16d5131e25f83e50e563d5426391cea0233f641224f97865e476a263c3c9097e01f46f28268897f0f9439584c721da12fc8f24f8585ca3f4c7a4c1dd064933b628484ae98db082469281c697bb14d428b4ab38d2a2aca5a9c1d5210d2d3643290c8898f2d3426383e505720aec4ef4ad38a522b4a5a6c4bf098e0f944ea82d315552b4e1bd910f0c673d2489b44c7897e131c569863324dd2b4e1f28ad305720adc5194ad3a4f60f9252dc3951f4d18ce7d48a5b0c652ace2a88f8511bd296e39590668c6718cc26384bf0e5643b4934463387ca18cc15c872b14b643b43958f6d13d5296e31984c70e5643b4272874f03fe0f9415c872b14ae14a42b683bd10820dfc3e9910f1461294e292818d111128ae1e99127137d18ce39590670e5643b426384bf0c6528962948f971a8518ce395863303e60f943958c47189a28643a784e50a52028c2b683bd06fe210c8088c288c673db458f44c7897e0f948f2872b21da499c1f244bf897e28943958938897f131c25f8cda898f18cc512854307ca0b4426384bf193d28961f284c7239d18ce1e48b4c898f069426384bf0c663ea457644c7897e131c5128fa919f528960d283e505a6131c25f8fa914a5131e3958f6d1f52289425f872b034a419c31c872b0c4a296c5a98ced19fa294423d81f30aae1d140588c73077a0e9c349814106fe131c6464a25834a18ce25f8fa924c20f9225fc4bf15b618cc25f923d07c918ce0d2863293a711345694633897e2b6c25f83e505a6276a25fc4bf19c212fc1f282d10c66328a412c47109b518ce0d291e1097f0f9425f89d30c662094512824714562acc5ee84c909ca18e46338ca113360504072806723f60ddc1ba8ce303260f02559c29b15652f7619a833b18b52ace0678c67066a2aca412c63313a612fc1e48a2517ba0cd419d882518b52f7651282470896274c25f80cf053628ac559c0f718cd28ae51283c9104a12fa512c63313cb477c1f249d387920f9425f863323d20b444e9833518ae209626480bf0e6e20924e9c3e50c6647bc16882cd097e033c14d89e513a6315a4f2c3c907ca12fc264863313ca2f748f449e585a225ec7dc4633834a12fe1f291cf0c721584231913b09ca07fc1e48de50c6618dc395873713ca289423d84bf1f1e0ef427f820b06ce0dfc1ca8f09066a31b2512c9e523a20f924f2c6390ac2118c89d84e503fe0f246f286330c6e0f94395873705a6289423d84bf1f1e0ef427f820b06ce0dfc1ca8f09066a2792512d06107c927be2d485a705de0bb485f802a81ef07fc4f7884510de13943a781410f9203dc5aa49d383fe27bc422886f09ca1d4c4e94193873e064a50fc3351565279651289e5143e28ac226911092af235419a8956a19f08941118227219d49de033816aa4ab24cc49785aca4a3172c2f94fdf84263f7a913c13103050f961f28bfaa37f088c12f51b98b36168431d519782821a4c501514f83aa135a0c9c54d225a06540c98f471bc5449642188650e0143162a480e501ce349486281c70076448a843c1e501cd2ace0ff89ef156613943a79086a22b11c426b510583a60efa87cc44f222943ce122825ea1d313dc344912498031174073447588ea102428b43e587ca1cac8768c00a16f180c31150ab8a920732853c223044e0c8a850c5470e3942666998373031642826f2c5cb0bdd0f961f29104980b0b145854c038d121b3a600c3e521e520ce31a883294030b1c5004be389f61b3a285c4f124fd10ee285843a97c30bb41b04bdf962a0de460a4bdd8e6e10f21f2c3e517f52f6654485ac97af15148064b4d8c66188a54bc6772249086610c8f90904b08bc4128322927314f480643e587ca440449c47bda37e37043de493987ca3ea454b443d845e10f249ac6750d9d0f961f28bf8887b0ba419143e5887a0f9454b80bf1272) (ReplayFast.packedGroup 6 0x84c27e811d8ebe3d8a08bc11d0002045a968c5cf0be52be657c8b05058a2bfa57ec36d15f932ae1c88fa695eb027c8b68af5005531f659b8c7d06e632aa5adcaff17460dcc5c74b2f86da2d6a572cb2f15c948a6153929c92831d4c3a48cb8922f250448b4cb384f232ca6f3c60d1bcd27a60fd89e8a22b1a7c88a50678eba419a68ac6a11a2910f6350843c862f0cd418b50418c5e410237dc6a10df5142e34f850aa3e31a9c91451e38bb6478a827d0bb209d13062ab84c08acb155c2b2404b8442012a09ec141027946a602c91f09b6346a496883330672315a2eac5d51b614b4e09884b2a5a331a41958ca2a59f2d4c8a252cd85fe1c6418252cb99b633542928b46a593136c27f52c78e9e15b2037c03700de0f7a962c01300360212961c5cb258316ec2f952bf802a00740424bbd889a26625d9cbbd1766138c53f52bd8b9618ea95dcfc30851314e62992bb187a0af465052bb85820b5c61652b5966a327c2928c9ca53b015c67651ef83ba146a659c19f253931d6659832b067231d28e8c0bf01c138067008f129283250415e82d7188d46a65cd8baf065e2e128b5cb9b175e0cec53d41938c42064a48bc9171739211e3a988470add379e2ea8de69eef3ddc5fd516796ca29c419d8b6ca167109438e4cb399660ccc62c50a1973a2e1c1978bbc93cb274c56d4193a1c6064c4f24095812a45aa7d1c8e517dd37f61ca8fa299ef03cc1ee4a13942637f2676c5d5048132360198a8298e7191c3374b798bc633724c2c5cb129f16dc2f9494199620b04617491797760b145bc49119222245c4c282c11281245e16b82bd129d24464928911058a245a629cb7717360b145d64be7975e2eac26f8ba6965b2ebc5d584e514f52ade72881631d451cfe113873e94d300e45414a5f94be2cd45f5836f18f525865348960956727fc5464a6d99c20cbc6334a5f94be0dd41b58be494bf2c3c1b48b2c930327fc8d48a9a92c7459c27f48d591aa29b24b0d28719d923965f38b1506d22cc246ac33b14bd1e8e197833b156d12fe10281fd11c9064e399872b0c424aec05f8193084a40ec3d188d5004a12fc34192b50e3a09741c5904892af255c4b148d583264aec3d180df00e602fc81d84250992186c310872b0e661cdc7dc843d0cf61c741c588d5256a1b3c12e885b2092474401084ef02b9235695d8621017e40ec25f47a3a57602fc0c9903b0836108c21284c90c72186c31085430e5643b430187330c4a1cdc6f1910d1302177c8f086830d9e1c7426e838b0f46009446a828921220f9493882d112c20cb447547a38f46488405049ef98a60cb456047a3a09208c44f7813900811df60c685250f45064e95d80bf0c421ccc39580e5257a09748f0868303260094824838b2141064e39592bd23c21a0c07287370d9e137495d825d10b618842ef807d00f201cc05f84c90c36150c87687330c4a3ee40c9843d16a634944f7809f04fe151c214871d216612741b384ef060a0b7c1f2877d1942327c56391ef24ad1df631283a305a21df43ab8ccd168e33546338ab3190d1df65768cf318e632343be8cf6a56f327c95b8ca0a57b039403e89818c424af24bec2d1133523564be88d5130a49644c049ef8e661cdc7dc802b13de198c0819134a57b4ad425f52b1a562271295dc6210e5643b48f283e4930f136487e4957930e0cec4ab4c6198ce11346304c21865a308295cc1fd02d52bb6639832d15d94ade2268c98a56b1cac39b92b38d061b325f3c37506d62f9a575d0a715d52b9e853815b2452345457352b186760cbc55a4c91968a13945324b5797f213945474a69a50e07f40fb8a68965f2d5c1b68379165d2d5e648836b16ad4abe23984fe9faf043425748838dba062c441870694db2cac1968a6c98ab18dc33d8fd6911b34ac446905e95872b0c1968c5492c7258c47652ada55a0db41bc8b32a55b2d741b58c96947328e418452ab80f609a25ecc50b09e22f62951c1dd03ca02847a64a21a5460b6c51052a983324082953c22505314a96028822ca27b425c42050ab826e0732825c1372155223e3a284e5111d306e088816c8c6718cc82f40918d260cd404885df02820cd48fd904b2279278660d89e093cf0db41bc89e695931ccc395853f159127a60fe81f313d14a8e51082c318993c3678686b31e1d3cd67848f350d6a3cca94ec38706c54a6e33e8300955708142b842a384d60a8a51dcaab14753f5e3018c238c3a16b260dcc1b05b6308a39fc73f0055316e134826100ea091260dcc1b18b53d261c883bc9e7704a47eb4a39870e49ca514c7330e6e0e1c513c2e51e920d82510ccb9058e30d2507c111061127865108a0f144d275e4f089d706760cd451049e1947227841968a2898370b1c60d4c33928a0b0c4bd4c238586308a507c2c5141d2aae50e82c514ad2a865558aa125352aae5228a33058a28524efc9df155632dc1618c4a95573cec61949dfa53a29523bdc9df0ef6276416289d493bf2b344ef82c315554a8629a847f095d4a7e4ed8adb058e2a8a94ecf3b147139be08184a89c0b38147378f0881131904044529b987a0b0c6505299839612640e2529787360a6294ac39b0246071252fca63065e297a93fcabd065e2ac24c3c957065e233a4b1c987065a258a4e9c9d315b130861628c20a3ff19ec1748300a3630304600473f8e7e)))) (q (q (q (ReplayFast.packedGroup 6 0x1641fb8f550eba4e3e9b88b18a71b11345d2538b82a245129c4c1f90a4a3f929c3c4f11f694ace3ac92b2a70b175c34d915e922b445c629411d842e0472487c923121e0b1448a538396fe2f0c1628ba2a703180c3028740a6fb4df45b5537f89ca050419a90fe94e7042401549d194e60b1c4e8537d9b3e131c9b5537b8c3e18642d651c9a3923b5a9bcc27326b54dde3948f8ea6eb3ee42d686091ebd4b761cd81cc992b107c2594b318c06182480a4b2f8e9214a43194acf959e2cbc598837919292cbe1b58b2ea523075c3958f5ea40314f42554af5a2da0e1c57a51078d364a4233fc7370e561b4a339c6730cfe16b287dc3971f7d3a9e77386b51dd132de10b80e6976732dc96e920121f52df68838bb293f72df416389fa9cff39fc12b8ea69cff39fc1248ea6a6e70ac49b3c3c9216d1ed630487b498630a5c86c4a378b424d9a2bec57d18620afc15e8a369863286416a8c30a6e30e44895536f8c920b8a138c3cf0446176c1388f4a9d4f39dc1268ea6a5434a84259536d9d4e1acc754514f8e52453a3dad109050a025c15842719a2a16b2046c037011a029c3c187890f6a1fdc138858107bd3dfe27181431efe3cea9b5c0bf056113d60a8869b09ea135a164c20305914c0e27c9302a6d3053c8fa536784ee22129b2c16922e54586023824f22c110d621a9172a6c7166c2c985ee822f1e4c08b53618d3a40ba0ddc18b06e606ea851c52721450ffe04783fea0f7157483d535f86fe0ef29aec65b05e94d6e1c38298833b067423b851886a30d4417a535984ba47841584af198ee2bc2081c03b020520c61d381410f1514462b788310a214d5e3b083bca6ab093c12986bea6a7113c6954be18dda2f821ccc399260d4d461c883baa69f2c647f3534d8e1e1d029a5c6830da14d261cd912c85c303ec170529d8e6e4a7419353478bd617b42d65237a46e07ba9a2d2f908512ace2cf85970bdd26064c08ab28be3167c2cb85f0a68716642c885ee8567089415953419a1a478c8f8533f8d3a0c9299ec2e706414cee84081c4a67313dc368533784d60a624c0c3b3130127760fe820113b94cd606c8a3ca66715742af92eea66310b425b8cbca117422c1ed532f8ba209742f947098e921c22996c64708d94cae8f180cb00c54ca629481f91f754c9e27b8bd0a64b1a6c26946858d0a19d42d65321a52a3f0298ac2f91ee94bbe2e783f2a1530684854525d8dd61bbc28e52238a7a35f610b8576882b1bac2d684150a39340e32986551a0533260d186f306c132c62e7915e95db2bb465846ef87a216f46be45af88961bbc2d78cc924ba112c37785af1992488c394853121aa07542bb52238aae155465e8cc9105216ba854c19d005533262ab8551198216bc664846f215140fe39586cf1bc933262d78409089616bc29a903e8b5f4c6c2aa85531992488c2d7505ba0b60eda2d7c6ef089616bc26b81d52641488e377844b0e52488a819d033076d26463ad92ee8b5f4c6c37785af08964c9429e85750aee1ca439581d507a6155c2a98555199232fc4c8847109b21ecc1f89314a64b1bbc22581d7264314f42bb5315881616b2989c44108861cdc985c1e509b542a62aa85511995425622084430e66425281fc5170a321ccc8544bdd8b9e136a413c1a3207d14e629c85168ddf1bbc2a9855119a61bbc2ab85511982112c985882717ba1ecc22081df099614d428c4bdda616209c399846f17b9209e2aa855119961bbe29e84ed262a4c2c225882709da4c4a375c6eb0dde16b2985c5550aae4c84204930b19794c8e58c8d76a6174c8420484ed26154c8698a84ed26354c7e0608446a63b37942f785cf088d4c6e2a9855119a54c662e6869f0b594c5e3af8574a61b181430385169afb181c2d6453b8aa6154429d854519a516be2df8d591afa16bc2ab8551261a0f5a98ac5530aaa3322989c5570aaa32f2987c5570aa64c3a6bec5b71af94c462a985550c8e11a2986c7f1102a4c32987c08f08054c3632084548207040c015530b8aa2155c660530983aa1352170c64f05c14c1e3ae83bca30b171c02387ef230a1eb4868530589ea27e2809c20520254c0611482b080c7018c9805303842615da79ecf3d04894c062ed83f6a1971a8c26c435786ae432a97fc6530ca21d0223ac6eb08e94bf609181331fe94bee27d86809b5f0de43be4dad9b5e36b40f74c238d321a5c2d646178c2e308a97ac7611ed94bbe29f8574a48f1a7484f4f3b8286138c9234b7b8ea6080c229857089a3134403083f893f31a6c26c49f193e22dec4fc82c3173d27d610685450252071c97992ef039a33a41cf839313ea484479d92f500f6367a97cc607082d4bd697492f51b3d4bde68485eea5eb01d4840859f0b2e17bc844501fa5ca17da5bac5d104bd27d6106854503be407a4f8c9f505b60b144f849f596ea0b1c4fa45d3a11e0ac431c85d2a5e71d7c27e8578a5e344e40158ff500ae0ac2159c22305654bbe1cd812903994bb649982bb12894bae2d385a9226a00aa974c5a30b2a188a973c05d08814b9612f92e38ba217ba970c5cf0bdd4b7e314884ea5bb29541678c12996f2fc49008cb6925f24bc499802aa5b7166c85f41158966045425552d98106014c02c844680bb0fe402e87b2a52b075c0ef8ddd252a04cc89152d78c0a188a96ac1111fd902ce0598d7e9ec7) (ReplayFast.packedGroup 6 0x35e1e78ec507a23b3c2128ed71c4a10b406b89ad931a4a4c45849a187a20f4c393875d0a2e26fa4b9c7310e4e1b3a4b7c5c92549257e1d98c3292ab25948c189b88a9b14e401283cd0a9a4d12490c45d2525247e9a9834f0775239e9d2897312111b860c99034837706ec0d2897a837725ec0dd86e11162247c87a890511ce0b6447848e7a72223f42288fa91206287c48387611e92239a48fc8b121ea2324482937111cf0b4c47946e192f606ec370878ba1ea23da370c97b08f606ec45884f311e20b6448244f3a1ea25ea0ddc97b0dc222c49d381bb09e61e2c3df9391079e0f4c65588e7135e25dc4b289c701620e940c59183089e26e44e587531ac5239e9c888e712b611ec48e82d91355239e4738cab1242257c23d891e92430dcc87c48e78f7e255423d89208f1713cc0dd87bf116207d4290939107a20f4c1d38141072232ac3c588e712d225bc2ab80b1089e34ac4208773031206344b6851f0e4e3d22473c141074e07d4290939103160dcc47389a70e92268444480d11449268627284e1135a493c4d048e7831605041d381f50aae02c40e887d9266e417a3c5c1f5135e25dc4e385570162062c418884d1f3e272a279c1bb11624e4427980b126e22372279d39109e606ec3df88b103ea14843c5937111de233c46886dd06e6062c1c88cab077a239c4758729227a3e7a9a9c211029e4ddc192478ba72213cc3df878b03164dc446844f3879e0f4c2a885550aae269c46e89a109e64e8a3c5d3910f1621349b888dd11de32ac9a988e68f170e9c0fa878b027605242d385950b4616741e783d326e2235c26d87291e9106ee0dd89328f3b00a400f8025002e24ba0ddcfa911624e444cb898d03ea267c1bd80a30a42113c69588430f3e06ec3ce93ab87a20f4c4b3882713254ea61bf8fa6a74f419c4bd48b790a61a4c34888a5230622da370c8b112f643d4370524f89de4e82889c3cd07a641ae09b84aa9a0f0e4c1dd46e18dc225ea4b9d06b138d24961e683d30d1212a2490c91305b225ca48fc92105b2270a486c7611e911f2647b918311fd1b8647d87c907a20f34214844b0dc207d49278929121a1efc489892506e61b746838cab1241243649483d107a624347d4837b1242352c889891f0dae145a927c7c907a20f34214844b0b2a168c31187bf07223e9c16c89cb12e641b44e14b2f86e62cba835c525137d1f261ca83d1079a10a49c88fa708c51b863e486e10c420e447d387bf079a0f44214844b138624144b989cb137741ac69546e188f64e4437087c90f7e1f2431089af121225dc4b28557016211440fa818b074a0e448958fa711de271c41887531ac621344dc8b7b238213749d089cc8f9316542d190670c451b862ca85a30dee188c1e683d107a610a42258cab274e1b8485d851703a6077c3938733077e0a5c7af46e188f600a42d387bf05ea1d1c9c88f4926e20e44395876105320bfc18083bb04d6044433281f103ae0ac411487c9120623f447c88f71192241c48085510162189c1d286e10322471a3e4c9bb111a25d446887c912a926ee4dd896f06e6493a9d3c3d107a63d243938517274b4e94293852913754e96481852312014e8e0a884d4a7431a6c544539f84d622329cdc13709614e661728300a72b1a3425452f384264bca9c9c373226d14e61e883d30dce14e29c8c639079e0f440658448a49b066485d520985ea0c027aec0cb1eb9466e34e832503aa3e420e4c20b072607223e5c1ff111e1f2c18b5037a49a3aca662d1fd061124569958f5e8e27423c85c919a84e309c4265c5b725a109c648a84cb010e02fc2e980590cf23d2c0ad80631fd2021401d908304e2117485a44cb922a01641e784cb2172032c7f48223211e176c7a5936927221c4c041803b198a367c138c27704e20a5c9ca4cc580b20f3c48a84cb2172088c065908f1e964e447f487130106004484193712211132e48a84cb00b20fdc0318cc50b3219e415680c3017e3d649b8920922553d665d68b9b05b627da539c54709611c4e1d8820f00ee3d6404d8a73206d19e685c8cc50561132e73f932b00c64e4c04385d50cf2132a386c7130e1a1d0233cc45d2735132e1e789151cfe088c99585db211e3d2c0ad93910996135c33c939300b2021401e803b096519e632a939c899739fc0319393010e117c48a85d50bb64cac11183b1235a0f3c9cc84cb273a4bfc33c88010ec94e762de93749803117403144cb80b24e4c042803d007639fc0318087211e132c25885d526564e74600463386e618ca9cec0df2737107c3d9539989de423a9cbc2e5267d4e563478308a72739fc84784f1272544468888a4505aa32829c9ce7f211e3d2c0ad9391122a018c7f485d5265646b402c83cf09ae4e54041939300763de29cac3b1041e01dc0f7810701364bc29c9ce7f211e176c11183cf1b3e142c9bd511185ae0b645194915922a021c888939316bd28561608a14a7274dc42be534d808609246a85111922a2d7c48a89f1122a4dc4043443f887e444280bc2c716ed245648a8c53202e43ac9a68391230d4d3610a8381077546c692d8b00922b478c48a937d122a131c1d58215269a175c8d853918bae1a9c8af534d842a46b49c8934d0b1e46c29c8c2150b3246c68d88dc0a69b188c3ae934d20fd405e9c8845d202d33d60cf8cf4a02f083c80b939198a6)) (q (ReplayFast.packedGroup 6 0x1a4c4aa41a98a1e21cc43a88490fc2237c1db8a2b06d625da0b0c6650a1e0f341e8874903920a4c0b081bb035211b4464871f06761af443988490a0e2aaa236c50f07a20f4c1bc925b0a52280c19d86d70db6145c47141a987a20f4c48383790a52280c36b86db0a2e26f20b0c46d03920a4c32687490cca158428783d107a61c0c28b88e702c225ec9438ff1108a210c426886f10ca1f840d48907137a0de441041a98a1e06a4464871f06761af20d4c379242a208419d88e282c30f4c1e885170e9219942a8850f09820d9c3d4872902c223b447188c9119a23ac36d88df06e60ea43148841109e1a443498889119d05861b383d307a2145c3a485510a1e07fc2b68841108621943e08373035205844de86db0e01058628781ff0ada2114437872902c21dc435e869312b222261e783d32306289c4b547c9879e0f4c49e918312910586394833502c21f2449f8a2712791f26394850f0752222405680b71e8225a4513895a8f83241c47a8901120a1c7c1d486db25bd1ea632687a91e9223ca3d4c64d0cca13041b380250b460dcc7a483bf050e24ac0e983628e0719942b086d70e4e1c0c85d88e714061ea446488cb06f23d244bd47a98cca1b5c3a4850f13651c7e1e783d30d221a4c3e447038e661b5c39887490aa20f3c1e883d3031207740ef84db08921c7c29488c9120e23d447f88fd03fe0ea40a186910e051c7e1e7873107a6077426d81d30e4e1b5c332850f14061c244bd8ff106f22114464890711fe21bc19d87708e130d9c1df464d8cca19343a485610aa2143c1e783d107a614a49d288c9120e209c85d851703fe23e40c481dd03be1cc436b8733074a112426d88fd11fe050c348870311ea06ec8c0833b22c91c0e31787a88c9b1d2428783d107a613041bd88d71192209c4e544c187a20f4c50186d70db6145c4de890120e6238a149c6650a1e148424b83ff0982143c1ff828d0a4200942d181bb12f60a1c149853514063acc1bf93b4839311b433285490391130610283770e11072608887490a1e49340e485231a5e26f447181ff0c9a0ddc8c0833b0fce1f9443788650d7a1c7c38141c98222143c260893303923fc4326c97b072607320e4d24d0e92210c42688650fc219340ff87c112f607240cb93b68f830ddc8c088211379193692688e30db61c141b8837711a225ec0cb81c88983044496e446d898211b492681370f822a246978e6707361932697d24d0a464b7449b4a89a49a1d2433280250b460a347298523137a238c0ff8a89067606ec4bd894b072607240cb896d04da0a1c72b4a898a1e0f3c1e98d8f232e26de4d8918312b926ce0ff89b68f830d9c0e6464d926e148c72944c18a1e125c2528e5088db19942b083d308da127c260836705f226cc4738e731cb203ec50186db0f821932501c50f26523eec0ff88c893671d2428783cf07a20f4c85d851703ba1cc436b84db064a4ca447f88f71192241c0a18691066a07fc50144c18e9215841e783d107a626cc72f8e5d1a5e398c7338529274a232485d851703fe06240ee81df0e621b5c39984db089223fc26088fc936715844d988e71ca5272e48081ff0db626de892856c93670f441e988272176145c0e98727136e0db44d949b791f20de44d9c3bf12f5235e1bd837111f111b62b0850f07a20f4c1ff846d1ef60bec17e8efb1df214a49d28371104e23e2287c3cd079e0f441e984dd0a1e235c8c18a8909aa4e843e187290e6207542bc8517095212ac4d9868d05fa239c7538ea493670f4c26e850f079a41aa492c75f0af1235e46b83d309ba143c4e548d78a1e1374889850f09ba49bc9d189b30ec625ec2d1859d0b2a169c46b83cd07a623fc25484ab124a26dc34682fd067626e41bc8e96a747143c26e892511b6138c4ce526fa772263a287d3a3131e143c9dc93b28a1f4e8c29e926f09ba143a9dec3cf07a2112c226929313194eee3ab874b138d4ee627088daa76f1c049dac6dd0db625b29d9c53d132d4ec61d183a9037625324d6c3cf07a2112c226845313594ebe4d3939112994eb616d82c7037625ec466881312a14e8e26e87c3274214f446d899709ca26729bbc44d0c4e211a99bc32b20254a9609882fea49f07740c0450f879a0f4c344850ea27b32ac4bd50f98d1242b2410c6db0e961c123e1c3cf07a64e8a149c3ff1c4a0a4c743464f83c61d02236c3ff051a00942d183d107a63b3c76f8ee501f6193c281846d1042206c3e1880705c645741a182891d0d3dee1e683d309553af634e83228a1f04c425740938126143a497c367125d3a9e1df895693970f3409884aa92fb1d24529492f876a44ac4bd43ff9c4a0f4c76f83d11d9e24bc06b801f002e00dc04783ff1ca203cc1ec87f70f2a1e2408c80a702be3dea1ffc3d11d9e24bc01b83d31dbe0f643f787f7102e1e244be8ee507fe455c75982f71d2525f601b83d90fe621641e98edf0b3a129477485b50c8e19b43558ea31aee3a9a497c3cd1d79035e1e68ebd12fa06ec4a28029003e009400b80d7125e0aec4cd40d792fa25ec1c8897d037600948c38343275637ec4e580d71dc93e7e7cf88b093970f441e98ecf0a063b7a4bec3d11f3e25f41468e251d9e023c4e5497d8052007c012801712fa24ba7cfc2db1335358e15c82cf14490b5616a82bf144b06ec4a249cb806e029c3c487f707b1) (ReplayFast.packedGroup 6 0x5bc7bf83670f2e1e643e2813d0eb614fc564871d0dae1ba4428822b0ee602b421c844912d20dac47e422b831a0c6209ec903276222f40c6813d0ee5011e001804509e613040a186910aaa1bdc287875103fa05bc9158f7f10fa1e5c3cc879b0b62171441190f708ce31cc430886310b21dac02385c507460ecc1e18d27048e08ac44987ab0dbe2144315898c808f1d441d186910aaa0f0c31e88530dbe224c2c6400388da1a442aa80450dee143c1e185070f2e1e6c411887321ee3cec2338049008e033c27984c107461d4435e86bf04b216c42e282cf0cde218443388630efe1dac0368d270006189c3d586df10a5011e41190f708ce3cec28786910dee152c3a8833b0d7a1afc12c85b10cde218c3b580471a4d141e2368045028614dc283854b837625ec1ca8fa7117a253416389c28a0f1a3428783cd07a60cec28345378a1e01143468143079a0f4c27984c10a0f29340888a7289831304022446d808a1a340a184b50ac213fc23644f386761306871897a88db07fc28783cd07a6035c7ea84a900ce0444290816b0867401496343b7874a0ea449f43198312064447c8fd324a60b7c18b88f6859f16c43fe884a84df01142a583cd07a61a349cd41c98a8e01120dcc1f303f6226a022c3cd07a6011409881b909f248020dcc0450262143c4cb81c9133e09bc18c81b90f3a267416788b1041e01f405f8803200625642258f9683730c640dc8131051a08143a4850f133a263c1db856d108a210443787d308663e241978959054208bc84889671f5a09ac16f834888670d9c49783090cca1dc218cc3b302620c6445643b78a4214a469788fa8633007c2ce820f00fa200c87942a1870e0b9417f426f808a25ec10883bb12f606ec1c892ed1335088603e8fe28393267c4cb822112362674022820704de07241028d0712f509be19c8333037625ec7f98f6d0e5240bc4ac41c9808a06e44c781a9008a1d24098850f079a0f4c4c985230ada211443787710cca0722110c8fb133a265c2ce85950bea088448d422ba7222442110c50f044206ec7f98e7e84430ce492d41b989e21f0a0d4c5372499063e2aa85531361044e1d183a9144901160228113132d05861e783d1124104f605880af275d044e1e683d125d214f421484611f3e44f2023c2db1161011646d899f008a0584023818f037625ec28785290e9207e42b688410fa6069c2a883c3035226f444a894b075206e4088811304424ed44b683731a66417c0c5910f140619241378937027a0e443b990e1015e22e2110c37f044225743e582df060508861bf82e5060506e628785290e9207e42b688430f3e21143cc83cf07a606dc4b681b902da46d40a089b683730dfc19a939912b906de1b98fea8353143c294874903f215b4421879f079a0f441e98535096242ec28b81110312074c39387090371063e28785290e9207e42b688430f3e0f341e883d324b60cec4de88270a6a25d496a84b0808f011c1b385290e92143c0fc856d169a210a023ca0f0a1e14a43a481f90ada210c3cf8daf0efa06ec4bd8367008e254487088c3058e2722023c50f0a521d240fc856d108a1e64023895902820cd40b640478e9214a40c6850f03f215b4421879f1b5e06ec3be86db12f60d9c02381b7108a1e641e783d30616460c0c7814301aa05aa0c7c9b5058e1f22023c04721c22302023c50f0e9215b44248551079e0f4c87088a1075218a445b404582c20f341e9804504562322022c161079a0f4c022822b120d01160ff899f0e9205842b085510a1e0f341e783d107a601143cb8799104621148e0856d0896148425881370e3e4e9441390bb0a2e425447c81dd0e6223f489f84db08663cec47f4045933e05841e683cf07a601148c180470456158428788ff028643fc03384ff01ad011e19d81bb12f643d447a8047113643844828391057623ca023c8f5058e2412022c045066a1e2c4ab404583fe1d2428783cd07a6011c25885210ada2114437804526fe152447b40478a1e044409b816d028223da022c1ff0e92154428783c3079a0f4c3e38045031e0a840a08693062e48cc18c816d0d7a088407885b104a6171c023811100623dc4258878d0a421eb407587ab0ada2b5c0d488410c5a44fa150c3cd07a623dc115c13703931524258418f8c96199c35e40458f8e143c0ff804502da03be0a08958808b143c0ff87490aa20f341e98111006212c4290856d1082213402280ef02361e34075818f132606444ac81a98d260c5c9b786bc831f0f0c1e883d3104e14dc47c889111ee063c8d78318808b20bc29080310a1e0f441e98fdd1326209c29b88f90e3e23dc89f86bf062e20c418c82a10b8603c402282530456046c3c987b082c30f341e8866502c223bc4e681a90a92072428391c08393211443781c9067613ca0d4c161139a23bc332850f0b2a168c48481a9092e0ffc149c28d0c4506a63a781ff0aa2143c1e783d3035206ec4bd895307520a4c43981c9066a25948c189b902860edc420846d14a602b405780b7118e26bc7a090ec88db0ea44df89a1217643b40c488c7015e1dca1dbc74f0a1e237c4d08f4925d10a4e3a781ff0a1e0f3c1e883d31092237c8e089bf089642ec28b90950312077439889af1816136c0a189b883931d3c28783cf07a607220d4c74f03fe143c1e783d3067606a40e4c6bd0ee2))) (q (q (ReplayFast.packedGroup 6 0x165c111801509ee13e46f280811426098c48c43d1844a0f3e70d82911d050f361138304876f1d1c89b438d844e0c66098830485ab14f427b84ac859f000c10780e520ca4482151c1f31a6614a43ec90991092059c18c426d8e621ca41bf910506c109661cd83088457000c99041c98d2605043cc87c710de05b418b86bd0377044482b41b98ba209747ed41a9807216d47d7419184a639f20b8c4ef13f1058666f8b450a4e334a06bc7370e561b2a014c03d0105007e71a8f1d035e398200bc57d13e1000e00f8003132e005c4cd82c52202251200fcf9f002f005c0d48932802f007c4bd4003835224cc0018017121a25ea00fc90d0005005e7cf899b002e0b5c06b40178006007c2b08191002e143c54e8367037205849c88029123a01f40b888dc82c3266c1628161128d06e6287899b0ac2064400b8a9d06ce0ecc31381b902e200a44888a9104d105c62b0819113361d4c28780170006019c0b881110d120c22014c0bf002e143c2b08191153a0d9c6d2802911e2496c1b589290dc2244a014c50f03520ffc00185a7005209a412f93790d8e08bc90441b993360b144a280bf037240ec48d41b986ce0a64139862111a20db447741a99336000c168801f039106464cd89ad132d04f605f838c8227082494c40a38892118a00bc113002e236c00180a3222e25ec4cd82c5128a02fc81d4113802e000c35588b1275a266a051c0a311620b5448d40a38146000c48d89590656007a051c003002e236c107814f1a69005e051801712360cdc06bc2cf12f5005e00b899a804b118407240178146000c88b897b065a005c4ac80af0455007e88b897a802f266c01280a30006445c4bd832d02be005c00f808512b246cc11540258a1e009414683ff02be005c00f80850146000c88b897b065a019c089825d0d8e266c06b87550a1e07f4001896712b2265c9de8ebd078615c409e82df0276211442087990fa64ae4088830906ce0e741a586dd133d035e0518003222e25ec196815f002e007c042825d12b20f0c0f29210804b057c0518003222e25ec1968113002e007c042899b004a168c144895921224bb2051c15f003e16542ce80170102028c06b8ff3123617cc50940d7814606ec19b891a8147007c00b815f0102028c0dd832d12b202be117825e8147143c00f801702be020408983cf07a60edc051918312ce22c44a2898f027a07ec057855502861dcc42080d7132e06e42b887491866419c4cf40d78a1e035c27b8002831f1ccc38e413d8322062c4c981a911f5028e4588945022613044bd895900061d8400f859d048a00a42d382f5004a168c145896725ea3d2447d893304da028c717830d1c59044e12c832d12b20fb4001869d079a096419b83a307a60f4441383cf272e0b947c2813b03ba079475e891b045e044c09e93bb0546112445a84f3031d0a8e001939703ba0b9401285a30875063e28789a3134e294c47e413d80061a74874411387da000c34e8259066e0f3448d90e906864eac00182e51d7a08bc114939703ba04ec34e8f8507460d0c2878113118e228445e85230c5e04f47f8889b10820e243dc82a306b9044e001869d1f0a4eec1728ebd045e4e5c0f281dd02760f4c1e88827079e460c0c781fd0746044c4e386db09e6240c473818d06f21dcc43d870689e700942d1838906ba0a1c9a484251f81044e001869d1f0a4eec9cb813b03fa0e8c2878a5309e62aac2b68521022513ce00182e51d7a08bc9cb81dd027607f428788450f3213cc146838707fe0a8418086c7022249dc13444f3804a168c143835d071223d415b88f287db000c12c833707da257c12c43cd879a0964260c32d12b111b6139829888cf08247d24439871208247e243cd84b20cb419b83cd00060fb61728ebd045e246a1e6c3cd07da02b400180250b460f3c1e880af0162251c9cb82e508cd0fb61e680ad000600942d183cf07a210e4450939705ca0fb4233c1dd089210ee3998a29205510e60b0894507db02dc16289aa879b24f405780b7114a05844ad413d8a1e231c4be813c87871a7419343198e9215b2167d117000509664bd837f26ae000a115c2c5128907266b188b0827b0f441e988b9104e22a2089c44b079a0f4421440f78d260cbc35e40ef8e621c72023c7d31a660b7c182404583264daa001c99d008e0f3c1e98259230608ac4cb8003008a14e41e880ef2626044c09e80cf0e9e14e428780f7238215ac47185250a9a232207bc841101e2114437874f0a1e236c4ac898d02820cd4349913324662d541379355006203dc1f6904082271d3c2a8913b063222c4420820311b6266c4c9811312b2263440781410d26189c05887730876213a077c25904560114077897b0392118c1678dfc8633143c8e082c9112d0b3e2d58595079e0f440ea81d7104a11220e4c4c101df072422583cf07a609648c1822b132e0ecc4ab83cf07a6460c3a7850f079a2aac422886f059e1994258811111b608141e783d323061d3c28780ef200d0b3e28786bd0d262562137c1ff200d09661158045079a0f4c27f8547272908ae00180450eb614fc4c783cf07a613b49848578837322c4229899a827b4ef44cd40038006011e02283cd07a61a340988a728007236c02280030a72264a001c0450d1a050c13786910aaa143c1e783d108da000c02381b9274e0e8c3a8833b23f6) (ReplayFast.packedGroup 6 0x13fc3558d85118a323468843db87b6091c6a9817f01d205e401d91a3049235221edc17f07b6162c46285b501d215640bc855d09fe1aac33685b5201d162e074849f1b090f6e074817f093e361407488bb0ab215742da88c51a2200cc1ed8a830fee1aac3c0858b22e505fe29088d109622bbc6ad8d2902fe34a46c28aef1a9e3dcc3f780eb01e2234a0bfcdb31b2a16d40bf48d38c92368c2da8f7315c21fcc19a917491a323446ad80391a5123466ad80e90d8e12142ac855d1ae234a407984ff02be469a461cd71145a34a245dd3331ac11cf60b4824f225103a607481ed0e7a0ac439681db1f1e15642ae850d0dee2a9c6ba46f783d2076c8a2450d8e5a1ce460140e98dee07b42ac87390abe174445d825d01d217bc23186811b4a143245dc6f70e5a1ce46018b8a8def16e437b40e98b6e07b40ed80e90e5a3e3c2e88223117617bc3968739126922ee447921a8ef346746e146f78a42164c2dd88ba87bb17442f941a799be230c56f417f87ae1fcc42c87f70f2a192441f866f034e1bdc28640eda35a35842d983d70fde1da44678d7102fe03b42498d290ef215647db83dc8edf00e43b748cf896e1de2466c6090e320a5c311450d8ab2156c0b0850d0a4a148c5a548cb81aa3e62464c563096e332a462c6470c9223146b848c78aba156c6cd919d1b9523165778d4e916b22d45a548c389c23342460cd9b1b3a10b46cc462d9afe02cc3168d22917f37342818de0917b006404148bb8966467c25448b98e4e1cc45f1409183fa024245bc7370e5618d431886850d9d22d65568b348627440c530836d14c509b61368a27064a1c9c18946e78ab6064c3ac86e70e8222ce30a861b105d08ae1cd822a9163098404348af818a032409748ad81e60f2a161c2b3115e0b1c15c893b056622bc161807f072225e2455c7a11a8522a63328304914f1a6c36748a5840e4084095924e914716dc311406180c231c2450c2090a92227e42581c6913b027c30982869137081c5d081c4913303240154511831a07e4288426f828209ba44bc53109da15e40ea90d4912b174411185b90d8a3da497f86110b59000e0018af49127000c9ba489180064e72339c0030ce5223e001937a9117000c85e488980063152442c003146d040e00181029107000c9a3468580061a1243ac00324b9185e0018616882b000c20a46eb80061baa439c003263121b600190a890a3000c99d484d80064bc2425c003210120ce0019294905f000c611482780064bf2412c00320851cfe001873e9047000c951482180062baa40fc00315cd200e0018c48827f000c09f41578006055a3fec00310651f2600190c48f8b000c40f47c38006333a3e0c00322411ee60018d888f57000c89147a9800635a23cec003191d04be001812e8f37000c826479780063ee23c5c00321091df600190b08ee7000c44547718006221238fc00310d91c260018f9c8e0f000c7c9470380063d3a380c0031e991b860018f508dbf000c7a3402b800600aa2d6c0030b591b5e93591f68d973a141488e208d7f3494050465d8cba144c23f46bd8a7a4c0a333c98b177a2652025c0f10c92012a327c87124e1193628d93448a7f0784327453983f214fa29bc5930a710ede19a853686e30dc41db464b8422247a31ec03707b118b6127918488771d7c21d462b89de441a2f8c75715550d4608483508b871b9c93e45af8eb64c9a2d5c20513b9054e0a9933c8b531d5c4a044758a6a11d22d3c5af1a75168e2d78dda8b3b16bc6b545958b5e34822c6c5af1b9115f62d78dd48adb000c14d82b31fe900362a9800c8ad70e9c8e3454d86e6220a2a5c1f91fc914fe3a4903c88f316a423c45398b3632ba29bc4e524c5143e1d988d48a0f0a348e143ed8e922b4a1e8c62724b10efe19d91fa86d307cc44742938d2e2a5a03fd2a7077e0f4495383ed05660aec953807f044e08941498fe120fe0da2260c0c10f6512fe19a81c910890f4e2cf85ee877f0acc14983d3113e41fc1df43d385260acc161906712590efe49682c512750ade15982b70576260a149c5970b4a0a4c95383ec869712fc4bf81ff11a50d1e1a38979057a0aca1a3c2b30536243a18ac22704463af203fc31500fe007411180151af50c4e0ea83be80ff01fc1a38223062617c4509420b841641f21a3c2b3113a0b1c491407f803a005418a807e868b089c1118fac8567250c111822510b60aca18ac22725490c4e113868906010c3e0a893048567250c15983d308c6250c18a830f099213041a2844f117d0c3e18a8943068e089c1118225099244e415587370c4a1cac39988bf015a077c0eb90cf06ca3e3c3a988ab061e0b4444f430f9156081445388a30aa2141c189839d118a0c3c1cd8898861f1b7410283a70aa2062c69585291082404c3e98773061e0d2a189c3a7044e088c1128ef71de60c4c777450786ce4a9a1a3c943068e25e489c822504460aac279c1d721c90d1e16d8998868b0acc4d4431587a6250c4e08223044a132489c82ab11761cac0eb82db1f1e25fa189c345068e0c4c18a8f3889830f4c4a182b309e6130445d44f387a6250c159845308a22692260c44d11650da649d898306d225c221dc53d09ee15d2159c0cb0c720aca1ffc5970446167c12f85f287db16a42cb85a50b3e49521e9c943099244e411182250556075c3959119003a)) (q (ReplayFast.packedGroup 6 0xe40bf83c501c635e42ac855d0ab602546e98d0b1b8e10b400283d90ede1fbc65f8cbd198226242618547012625f4663409581da03a4027803907b21fdc3ca80951b9a15a46d4409581d200e402783d90fee1e542af8031009a3f2c04a85691b4e0016074804f00720f643f788170ff21da40bf84b7085a0014456409581d2013c01c83d90fde03ac3b480ed009a16e42af80311f9605fc0f68dc5028e363411181b90ba2100418582e11b42195c449404f801a013c6c240058b12161c002404f81c635e42458d70801b003407485b50cca15642ae84370c8e33dc2fc8a68801b03a42da803907be1fbc3fc87690abe00c40268fcb02be091c0bf80e31af202cc0068d99083e16dc4638095028e013c6c382250c1217442d6864514d21aac5c5400d81d216d401c83df0fe621643fb87950fde03ac02685df02be00c403385590aba156c324825301e206a43b6883f05c629a433783a722ee07cc3a2800d10fa45a429c8cf081671fe43b4855f006201347e5817f01c635e42ae855b044e0b7c8ce8dc3083e16dc4638095028e013c6c586090372174417485ac812b05fc225855d0ab6231c04a88c1085a1de2002c405000a0faa027c1e31b2501360718d79083e359c6bf815f049a34140bf80e9007235fc84d87f1102a1fcc42c87ef0ff21da42d980d302be02d4059842d1b0a0fac4628005000e013c026915914d219bc201876f0bc625f422a415f82be11ac074415f83b607a4355815f0fe21dac0bf80e91afe034c2d98d1883d31fc43b580e903d235fc0698fbc83d3076c0f4815f8fee1e543f7876901d200e408880e31af236142458d711186057c1e080ed1ae90f062af80311f9635842ac855d16fa233c12e8d4883d3076c3fb879501d200e40718d791b0a122c3638d711aea15a46a941db83b60fec6b087ef0ed205fc01880e31af2157c20f8d67085a051c6a4825d1749076e3f8876b07f6358407485b502fe351c6bf417f83d203a41ea803101c635e42ac855d03b605fc6ec84ff02f2125c240815f078110de074811107aa119425741db83b610dc0f484c51ae910de35580e901c635e439687390d9e126424084371a7e35143238d17006e2a0a21bc50501d10fee8d6803083d315742ac81e907f643f2200c05704ba409a1fdc4dd0ded0f2e1bc901283d3137428641db83d2076c69a40e981c635e421380e882c7038c24c8d7881d305fc0748db71b72347c01891ad1b6a10b40f681db0abe039c99a40e981c6107c6bc406b8b36164c2f9403181c635e40188d29094a00c469481631a2235d46a980e31af2361446286b7094632346ad403182c634446ba80e31af20444035803109162bbc1fd8d84806334446a981631aea05a40358d5b006204446b888c301e633dc39e878d0b0603a4200406b9a2200c40b18d751aa605a40718d79079635c42b4878d0f1e1da440b86d5105a458403584a11b09058e6888d5301c635e4275843702c612543558d5b09d235fc36385059b0a2314534443789d61aac6888d29086e35fc363849d1b0a356c4628c8c89d7038c6bc8505093234a221bc5df022210da274c0e31af2356c2d98cf71ae2122c5778d8504a6353a0c6c18d27110fee6a78d291ab6059412943e981c635e46b8848d1a510f5e64d84e1158d0f2e07184891af10f0669e8ddf1bae2b8c6dc432990ae218a129c5b51ff9094651989e71491078e5778d9082ff038c2128d7881eb16f4466406b9a0a191c071854f016a03a402484eb07960fa4274806b0d6203d407c80b1089e080c7c0856e8233008414440ed81c6125c6bc40e99ae212dc05a40e381c6046424f81e301da057c2ac855d04a5038e08c81e301da057c2ac855d09fe04640748d7f0cd204dc08c81e30ab2038a08cc0ed02be04640bf8aef0609046608c91b701d9046607483fb01da354c0b38d74822f0f045a240ed81da03a46bf8d531ab604646c288c51a3a01a40d78d55022e219a08cc0e903d21cb42ac855d03b61ce4253849b0da6060412940ed823203a46bf85b304a200e468880ed07ae3ffc19440ed81d20fec0f18d7f0166127c0768d7484a303a46bf85b307be1fcc3f888590ed6354c19480b304a2350424f8d748653354c0748d7f0e5a156439c855b0d9a361435a88c519ae33742918f3e84a3354c0748d7f0b660f7c3f8876b0fee1e5406982511a8217a46ba86b51b0a1214461411981d204641fd855903c6157419480e902320fec0f1806703d215642ae81db030a094e87e8d7483c703a4396873922e21b3208cc0e90e5a1ce408882530b16046468786cc82330444129858b15de076c0f4806702fa00c40748d7f03da15642ae81e309fe43f46d08dad01e204646c087931b7a219c2478de90c9235522c5c1db03d2019c0be80e90e5a15642ae873902fe36ac3168dbb09361b4c87e8de084a7076c0f48067022205f40748d7f08ca05fc05982530b16140c2fe868903b607a4033817d0a4215642ae84ff083a12aa2fec0e90e5a15642ae87391b5218b46db849b0da643f445f458b83d203a4059822903b604440be855b04ce29f20bfc0e90a421cb42ac855d0e721b3427f84ac81d303a40bf84831ae205fc20e8d670b1605fc2118d6c8b17140c0bf81db084607b42ac855b0abe039c52043db8ff2205c2fe417f9ab605fc09883db01d205fc24f85590aba) (q (ReplayFast.packedGroup 6 0x3a8200ecd7d0e79001e216844b0eb500060a384a70002001c20e8ed2800f051c2518001000e107476840079f960004003841d1d7d001e0a384910002001c20e8ecc800f051c24e8001000e10747674007803a000412e86b7000e002e211841d1d95001e25b856309ce20ac3b488cf083a39e2000c1470922128c24e801d04ba3f2c2ad80011c4a389c70a8e231c3e12dc28186470e8100060a3855b0922128c24e801d04ba091c7e5842300023b647728ec71dc210b406c9331147a2d4c26a40018b3a002c7628d5d1d823b0c06c8563000e10c421786470d6e000440d8817100e21846af85810cd9000632385031aba455c234932d1d1e12ec25c80f90002203441e8d5f0a5614b42ff86fd03563ce2000c78900020a5417b8eac800f191c281856301b2023c201880d101220143c4881d10722054234932d0a5614b422c84bb0972001c00080f90dfa1be40d5863f057602e479c400b8652002c73d84a11cf9002e28180510b92002c2c087391abe12dc406880923921dd43c4881d045a464c996804d05360a740008e870e5a40da194ced51dbe10b406c8563147a35f4660400b8b92014404785030c8e002c2fd86010eda3b5c8e48e87085a100c40688090eea1e2440e822d23264cb4026829b00020ca481b476d8c8e12dc3a0c46910321fec467455b8922129c251849d1f963b247758ee31dd2108c76e84a1885a1d6a0a3c4230ab6120c7278fcb003a091c12e855b092a120c72684a10e5e1074161803d1ca6392471f8e4b085a140c8f08e0b01b2292c0a3819d0a32406498687b11116068414591d92325156e2ad8e4c8e73140c2c085831abe202c234455b884e12843a087391f9610743b6855b085a4cd4705476d9c2639b406c842d1479156e7068e6b1cd203642b184b71486156c51f475ba662158c2ad8cc08e833f2c724473d9f5215dc2ba81d70e560ac455047399ca2123c2508e4d1caa382c39786b701b2291a397c43b22751286726872f0942126c6be848f1f962d4c26a8e531c9239444648e4e8e5f3954213801d04ba091c7e5841d1ca639247058e3f1c96051c3d887dd12de464c186829b1c861cbc14e8e410c120ca472383b503664622397c2950522391c720872d8c120ca20a3c7ff028d1c7e19a870d865e2b1a384c73b0e5e1b3a37bc69b15251b562f790fd0b9a134a2fac2c304ba10ec35e8de50102006c4454099813a02640bb445193ae114416d8a6c88a332642288ca0803b17d400e8423010e1b0e35e913a8d63064c1d043538b7617cc96181b906a607b2337c21516d517d6014842300a6015c26f87a718a5130e2dd8171098617d424185cd09b50076211866f003a3932244c2d7058230d200ec423093a3b5c2518423093a35f401480711f96015426190fd003a024c06791171f9600a402a84c321fa108c2dd85f30b9a1a041248489168233441bc8c9a8cdf00a4029805709be021c32dc5f71026005a26fd2c30561092632d8fcb0052015426180570846137c12484231dad0926014807100ae108c7e590fd091233446658b41174e14a412491171935122633784e109122992337cb4509133b0425b8ed5092212242d88e4c8493404c1248e7a89bf021c76b8a3f149227ac4fb8a430a52137c523881326c228cc99b8a228cb700a4211865a8cd30a3482482830d95196e00e8093010e04ac02a87908c8b023c0d78035235518b6375851c8bfb03cc0d7803507b61e3408d45f9a03246722f2c86d082202822d8ced9035e38822c5ce191d4a06bc722458988221462014c0290d1217da2c3c0e71a4a043c3d54419841e2d4c0c04029805200f4960859f010a04c445085cd0ba2166c10785f709f64d8469a88b925f61b3c3b0858721f20c141d0834f0831161e380814b196649ca20ccb530832208a2b4cbfd17ea137c5fc45678a52148c5a1455f833e15760cd802a8a0b16ec928803d0a0a106422e84490192020a261d0cb13f2130a2adc5770aea0754898455983ae411a2a7c3af029e0252096c0c50176118a08fc11f025a15b2286c20f017e0252282d31f25b113ae5d689f717564c7c9c644e990e63e1a136c2e506fe09b2262c27f033e418c7af44c38b7617d2232c75b17a1115602f805b012910de2d985c522960b342f244018baa24548f143fb80fe04fc0e543e998ca0cd456c43e78dd20e1438e43d98cfa22421e2c09b01290f0636e837326510ca614b89fc861716dc38f92d680c30184185816902ca3912185cdf502ce37ba030cab71bf50016002806085c7001444a42e1800a4e02129c0050e190936002923683df001436141ed800a4d720f4c00525ed078e00292fe83b7001479e4177800a05da0dfc00516a106e60028d088353001432d417f800a06fa083c005020d058e002878a82bf00147b340ff800a3f62076c00510fd03a6002870881c700147b440d3800a3d8205ac00501fd02ce0028740812b00140f7409384121f22034c1f706d640cc7f6404f905e1b3a026ce93061a39f2004c00500c20fda000c0090002029a01cc00504461c2c38886151fb216b2018c5b1065219b2006c34f05ca159a002c00d02c6157c01880051a3a01a47e580e902fe00dc0718d79083e35846ba83e91ace0f6425b808f085a1fbc3b487f907ce1614202400d9a5200160718d79083e013c07980e9001a157c018804d1f96) (ReplayFast.packedGroup 6 0xb2e75683eb05960fba273c2551d2d137e04785b7265d101686f842e8597027c97c8fc3083e068c7c6408f9c36046c0478eab08463ac406c841d088a28f403183ee811f3adc147811b054e0a9470d83b1051a137c75882cb011e0b36216841b0891023e01b85b30c1201fc20d85db00c6423c757842b011e0f7c74b87ef0fe21fe43b584050b0a17a435a921b1d7216f422842cb85960b3452244df8b66190406c8d390fe21dac40a84570856137c69380631d59137e12b8e968987000413885048977057404a44b98cfa0c2225bc4a10c4512d631184a103260ac2250c3b1054e174425044ad85e616b2250c5ef01d320bc074442d885a118a228c623139e16b43ae907a88771c440f1442fa27610b67d3921a87df3abc2168eac879f0dec65243c78b66179a147c3cf051e0a5470b42f19d6e0a54714422da3721f0a08dc22d02360a3483483c704d2097c2e8807f21b218242db801901360a142d682f10dda0d821e3c28d02360f1c6a643d382ea05ec04a43c7a2562a2c86c411b879e0a541478e17045a182414a811b051a35341de93070ec2188c36b82b58b6e16f471486b51c5508b687091e482373a5c14a8e1881f3040401540a980a649b2052c1df03ca043a02ac44b0e5d00a65118a47065e28ca005c86d0a35000611680a91aee00041d5875d260e001e38781b8800302a401e85bb000e029402a822d023618542138423005203e400093030bea2a2c4c08451050e1b2a000c22d015235dc2e691e1007a16ec00380a500aa046c21180f900023f2c89d82b5078e002c76b90c10ad10f1e08886cb0f6a3fec37480b30e2a1c4418442b59302275c16981aa815308b430a80550586109c2118029000e16ec01e872f087617ac342882f11061c1c34092fb0fda120c54580810152198c02986cb069e19a2116c05501f2001c00081110b7608b485b86230c1209261568a08845b107421385bb007a0eac85b92d71632188c2f785a10ec23e4440980e303de1b3c0e98081095a1a6c28e801b08fd015607c8055222e43b410a83bb1aee1c5458c4055884600a403980f9000204442dd803d056a0f4c211802900e603e40008111007a024c02a8007005200f47e580010222029407c8423084e01f403982b516a616ec2a1861504920fbc6bb842f21960f1c11689c4856b11642dd85eb00aa185415a882f08d3064c074445983b207ac07342b5844e4b3202ac5bb00aa169431140559a4a10742dd809300aa0c1402a830907420d3c17587ab014200aa02ac689163217ba014c0f9014a001c00081111f9616ec01484230036014c02a84c3084e261423482b500e2116407381d9094213fc0f783c325ae3fdc96644a1807a4b042e6888710e21a0458c4469a60632dc0434459a22e17da15ac0f90052001c02984df00aa00040888087056a13ec2fb42b5810e060410882b4817302e4502444f8dd6145a1e6c055079910c62fc91528807059c322432989de051e082815c8237092402a814f010103e61468007000204442dd803d083a186407c8147065202a403e800b0586100c08d867d15421ea43b8827503ae1df208dc03d0002044420e842701f20a3430c8147065202a4005807d0586001c2dd811b0959100e7bc912b052e208a08dc31906121424330810d052e0e1c2e68823064e0bd2054c4270846029400081111f9616ec01e80a900163b5c08d848f080610be2f790fd0b3e13a48658b531515100e2f585090609046e25686d50bd62364342400b884e108c241800b1c4102a621181671dae120c71084270846002e2d880350846046c054808f0015046e3c38f6b023603cc76a43ef8b7617bc2e6803d090613fc26d91a9079b2d4c04043c789fe0d4c71c81af1e610ca60a38427084602940038001022216ec01e8fa9260610ec2f7859f0b9a0ca4545882525ba16c41a9c50f16690ca62dd843b26063ea45a9910104924a0a0d5cc7722a22bc20a3c0f9083a108c0528007000204442dd803d065206ac0a391010be9051e14d82b3065244ec5a9936b1a4a051c89a87c2865301f436141ab8846029400385bb007a06ac3978081227601547d4824908a106ae07c8619083a108c0528007000204442dd803d16a63494124814703563ea421d9282845b1c7c62b833b156906ae0d5821d872243820d5c027256e06ac4e291351105051e5a982491a4a08b410e814684930f0c19385cd0bdd087621d821d196d051e0a392b6845b1e9c88b821d87a61eaa0a3c1470d124ac20d5c33b13a61e8a0a3c3cd0dbe1eac0508297061103e621180a5000e00a42fb805300aa10ec1e180f9227601c43d38fd081f303e41b3802900aa17dc00383c3084610ec01e801b0032261442680530c4200040888147010e033c073824903b2126c36483530609051e038865a81f300a402a85f7014a001c1e180f909f61b241de8fd081f316ec2f9859b1f9600a402a85f702e2001c1e184270036107400081110d120c0c256919d20320bd205cc0b917e503c639a851c8173113c5fc40a5883a02e4213800700023f2c74d8e9d085a0f1c0888e771c32162c10e80510b9200d404780d9014a1e0c3b487f90ece0fbc20180f301e212d42808ea1233a3a32003c5d104ba4b02000c001000e02e62118e9e800f0004003804d883a3a72003c0011f963a6c722849d094612447518ea5000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35dc58c87150e1e07a2215c82f08551bc617283a08dd702ec3cd46d78e6e1cac36746d588c2488a361c6ed0de2220a35ac5cf21951ace093802a8d431cec1d681e709b6121c8a98485060918fe17387aa815702ac31f467985c21a12320c06304c1183e39d81e7130e35ca2fece5b1e0e38c478285fd1e150a464b19205085102ae30782910156190208ec461023919b638c85bd0cd30b8431146459ff21b3434e82448c83445c8f2460f8156499c05591d2881b454c2584291815601b4146829114120e5414680ab052228243078b190dae316c9a980ab00da0a341bf82f90819183e0558291051a282403682bb1f520e4c1bf82b924ce4772148c0ab00da0a4438a9234852302ac1468b190c8201cc1308245211201e4036860f21da0dfc394905d0f3a008405d87a708360fec0ee832505f20a44322465b8c36185429543658336025408283648b4b16942cb8622896b006425a440da0ba0a4674582910d6a49c21e3cf75211d07ae20687b283b307640f580e08577475416982bb13a90ae603683670cb60f1c15c8c47189a2c7c29c8c288cb701b41b382d30576278c50e8a110a72285a322cc3f05763382002c00507f11906134863f815647aa307c0ab23c9162e10481c68a0f0cb454e40ab8156141c0d2858a8c0314ac05945ff8d0a1b3214ac019052917ee00283f48bf32f9c5cd8bb123622eaa2facb9b153a2eaa2f4c29b05660ec405982b10a56176412145e7830e10943b145c3865a2e322e0c4dd251916c605a81628b1702ac8ef45858c0a1bb42d64295801e0a522bfd07b0d4616b22b1c1ff13b1156e90790148a571a9435085ac8a371bac287c86d0a39140630780b289bf1a1418244c78c263f0c34291fc85a31d343a78cda83571aa4059416b8f6a0ab206dc6090b5902ae055826900da0a3406d921b102608641bf8a8b2212139a06dc0ab04c208cc146829b0566036c8d9826907622cc434282f10da2164c30d807d034a48fc26e806d076208cc11880bf202a0a341aa8067242206ac2d481ff05a2112c06f8571012a211409d879902d60444182800d020a0bd2168c1a500da0a3423384df074106ae64f82d119b502ae14684c704d20a6c15983b100da46cc13082330356486c7d4839506fe139c30482a506aa46f488480ab0b26008454582f502ee0c12273cfe908af44ec23186ca83570a3413484c704c208cc8d9829b056602fc598807d034a02ac0d584e7240e115c75144e780da0a34263823300fa139c3878715017e0a6c15983b10c364844449907b09fd139e1198231017e0a6c1598b310156069403c84df074204dc45044dfa02a02fc118823305360acc13f800d0dbe12de0938304896b00840ae42919d120a447144457a6da1ae435b8eec86ab0d5404d910887af0f5c64f40898112492a228c70f0e2a02ca21bd083221110be0eb81e5023e05f2216c193216d10ae170862303260bc2202d1f109fd0fee36f87ab01410dbe59d836f19010f261e483fb1e4a1adc79043fb8d6a1ae479143ef85d6043a1f6d2af259106ae0d582d1231e2b1a1f5c3bb077a075c83a43cf82461eaa1e4cf031e021acc77f43c793da28c45288a5707da286206dc63701b50c2e03f81df03ae209c0e242f181d2188a166c229008606a418f82e10b590a5600d884c851f1cc439386cc8237046c1e78b3482370ddc1ba8b4a81b71cdc39583c9098e180c85b86730d9901b606d811b00da02fc147860900fe0a34166808f052a3e0c13491de852b046c03681a5052a036c2128e27083601b423080df1c360a348ef83fb1c32297c1da901925690a56146828f0c12036c03f811b00da02fc166808f052a0bc2166c07f26e60ac43958733098e18dc33990b2852b0a5408d828f00da036c6008ead054e108c75580370b6602fc304828d07be1fc43b58437059a43848ef42cd80fe08cc0558f9a81b7036c2db806d023602fc147860900fe0a3425a40db80da046c05f80e704121e9c17880db1c3638843208b4706ea328206dc2f1052a3ac4320806d023602fc07382091a4a03943d38cb7019e0a3c304828d01b63aac2df8623083a109c2e192cb1d690ad602c80630cf1036e32082950b6600dc69c91df0fe2091c3b58815078e351c22b85c11d5a10ac6e0406d851e046c03f828d01b601b404782b480db01b414a811b01b63884147807f051a023c85c842e81b7046c06d828d056a0a3c08d82a7054a01b403f80db0c120a341668295084a389c1d8828d211e176c90d80ab08a238ac30d86ff14920b4c67140ab876202aa15ad0b90859036e03682951c52388432082b51bd6036c52242b580da0a54710811b051a0ad420242cb87b20c2215ac27104c2046c03682950e2638a4710864100da0a5470c85db051e046c1538609076201fc146921b260e0ef42288fbf19c61d8415a837b169102ae2de88910876188a036c06d023642e4146842d023601b485c828d085e3ac2047c5b70c1212da036c28f02360a9c30483b100fe0a3404785b70ba216b4036830b0c46034c21280e908763acc38e8eb90eba3a5c35b8bb280db137c6fb828f0c12023c2db807f0ba2046c15383b1051a01b48478451243501b67588e1b005e035414786090b6e01fc2e885ad02360a3475690df0092139c03687770f021da43fc87f7059616142bf8d391d56107475783ef0155) (ReplayFast.packedGroup 6 0x2d4c68a840706420c9c11386a5111e4df20d0c1a10de91476157833d90b6314a157d14300ae450405f82ae859734544474085810e02144388ea3059639fc36a8b2c8597450c7a591411fb602fc31b90150b3617648d19211007620b45a98425096603d401c8815206a2c62042c087010a054c8f8827126fa187c30c92bf21d62224295803b064e0c8c0ee8b5305d2109420d85ad0bba1ccc28e8114810b02147518087000e0cf48d1861f0c3200ec2ea8425044612ac25986550595224611d8c528bab088c5a98d150597314c11d85ac810b021c0428e7f23e21b545be4085810e088c02b808500761b542e085d52656176c16591e28bab170487e80630baa4c5464a888b88ba1302444c52b1049221e17282e9111e0e82426c07f1099221615288508cb7196c3dbc19308a1087e10f87b722b900e630d80388a23149428846bf81761afa43fc4c91125214626488908ea301fc42840f78ea203da43ed139111521e62648888903f164444247a98d4e207a29bc5a10a6d1dc626487a88e5f13243b842dd800e0b72315c74d0e5d16260fc8a748a0b141400041a183421622262c0c3098914361d8850c87cf1d741f34355852e0d520aac1550c55132626482c281ff08a407f48638aaa42ba430c0332115215e39b903e8f3b429c3ce43e5800e0f92426c309054a08ec1ec483f9eea08ec284483d8f1a2fc2179c2f306c10cf619e916686c7066c1b14351860a0d441844833802222f2381c325214e1c0a412d0a7104920b626e89869057319456c832d193d103633986ce86c701fc20683628213042404a48278ede2eac8098b9a902f0a6440b9186903701fc3d5481996022ec41bc8b9a902f0d6c17f4333967a0ccc59248119f122a74290844b18d920361cd88331b4914e640683950cba428429c832e901b2044406432f971e2e041978b96902b3f6c2cd92c5234600ec39646eb8dd62b422e1c5c3150920465ad837906d62e62406cb0915fa2bfa1aec2eb06b9202e0fb874b20b5201e40187f6895b1d2c82c886a881b09ec2568360860f103418348058dc2135a3ffc36b19151fee03c86df0dc2041c26d47f781360a2a3f8c4ab020e04521c5c38b09651fb603185cf23e20fca3eeca1f17b51f2606f80dd012915fe2bf80b28f470dcc29c4795951e2f6c8288bf8849737d41258e768f271154120479189ba34343bc40eda1d603b437491088f1f001c3bb43cf80fe0f3c184478d962e0de460b478b824604cc01541919bf60644773478997fe0de4587478183361f023bcca8f10222fe22afc3ad0abd0efe5b28b6d077e29c219ec33d17e20cdc54d433d86720cf454645af909616ba3bbcb5717f91dd6114823f01ff010c07f456797d62a745fc44e789ce2b1c19c8adc879f04cc1e7416182c2159c5a5852519b11dbe5d88bab0a522c022afc0850abe0f4a3adc07f0396073401d884a8e8321b428c40f183c203c239ac1dd01421c0a240c6f309011cb617a82fe8bff1a7417085fe8b0f2d4c2c346eb97460cc462f41bf837e1baa386ca7f173a0cb45c3451f976a2a142708bbe8977057c25d44818a3a120428f465d960e2bec1978afe8c9302d408384ae8b5f157c1d0409d813a21b420b44e7867a0cdc65144a18e0200ac05a818088af192476e425b9dce096c6fd4395971a2e8c1978bc4871719742574385862629ba055c0ab15ba1c3455a42b98cbe0c0215bc2eb0dbd02ae8c7832d067631a2036d0cb048901863d58da4800f0ae403082b7051a01b4055800710f241a43b08f8f03ae26147af42b980c20adc146806d0156001c43c876120d20ec42db82c30c1246f4417873480c302ac2db82b7058601b4146806104ba0ae48c884570bd60e1403a807b07160ab415587710e6e1cac9b381e501861c64367817925d50e2e1d8860908561d6c178438581560a3403682b700c20ae422b825d070a0ab415584e726ce075c2d74385851a01b415b806101562a2c2db91bd05770e2c88442b98156018414682b714123ea41d5806d0b6e0ae41c287611f22075c15d839526ce188c96b80b30c0e4e142244385856e02ac146872d1411018605585b7051a01841c287411eaa1cac3ae91bd09411db697984251ec512862178f5e88af0ec437c438580c202ac15b806d051a28241d588130df10ae61c291bc80c302ac036828d09421d041d586f91f22075c0308f5f072a4d9a030c28d01561d0403683ab0df2097c7c881d70432128415d82b9051a02ac2db82b7058601b4030839505ee22dc311919b0c0e458c22442bb856e115a15cc4dd0571018615b80610575128605585b7056e0b0c036828d0c1246f41c284a104bd0e1682e838514110ae615c806c8ed72a2c12f47698c0a1bd23b3c09b22f51d6e15483d28e830adc8e742b987260a3415b8a0900da0dfc1ca82b88e7b0c1400683a0856f02ac036828d056e16dc0039117239a0ec459886230e2a1c3c0dc85f2800f16dc9a78b8b0e2a4df41d580068e73026c14445598ab240e2003c007269d1cd638789850165001e0038fe68e5f1d3c3a28cfc8e5b01b41d586f8856f0adc88b83ab015601b414686f88e3f299c798471384be1bf62e881da856f02ac14685b7056e09748f2842d26d510ae30491bd119a20bc38a86ce856f02ac2db82b700da0a340ec91e51662188c38a870f037210ac0f446f98b6e)) (q (ReplayFast.packedGroup 6 0x1cbc96d82aa826b08a402141258f462302030c125026a0182282c8b50ffe14141a18373116923be6508ce306f22d1a476cce319be1134663485393ee2eb42298baa8ea718a4429462b8c561d243a98d00913323b40594617818a22620c7c72b031d07b608281ec81df1ca407741c181fe185a0dec1c1037a0252476c0ff0c75209e3d18c7a8e3b0284370461d80fe1874383871c9033329462082c519c51a96932851884831a9412047ff8ffe32923a7c7290e9d028e20d80a28e9f1cc439b857e8e771cc439b873b0afd197604f835b05150466308835b023207b219ccbab17222ec44468b0086570cac32e43339032209a195c33306720cac59546bb8e9e41543a786ba878b14ac8174097812e0f123c4c335189d046e08d878891d7001c4c048e7994a2b7c1968c6a8663239c19b8331189d239e55e832b15611e461ad879091a32a5454742b985720e1245ec0071409159e0038566915b442c64f473583ca1cd2448c487090a0c223f6c499092e0c2238dc71b20450e16180917d0611095612a8df880bb0174977431386260e14568836b15891bae95688d082b3001c0ac8fa9242505966ff81651cb5170e37588bd0b851e4630886f48ce304dc18443f380c60fca144c6cb16cd096e1128670847f001c5b34159a44e001c5b3815904b6056400387a50eed05660ac800716ce37ec12a8ea282b3001c5b3824b000e1ddc34487790d361b3c44887610e1217440ac823f0be61e443f6908302b616ec7f490b50512026c456845d11ba086a125cdf304952396245830891c714ac19343f3a3e20fcc67785d7064d237e46f8a7a84b7096c70048df970a0cd45d748dd8a9204dc25943238a560c8a338c6710d09236e2dd83dc8ce3183430880e288570894215466b820a0bd22c1c6710b0619aa359c1390d6508fe7a591f513f105669a0823d23c608fc0ac90ca91b302fc93c455d8e6e43321afc35f06c209fc2ae48d191a2320c1b98cba910f168444348d79946178c65048d586da2e42405c3791015234e13b852a88af115c74848d1a55a2cf23ddc0070566242c160893a821300ac082c10502110dbe472836f1f450b763dd82dc919b2d9c5fe85e317f523263ac86cc8a6714cc8ca460b93a22a02280c60b0a01231e1f2901516d513ce22184f30881095e12b8eda918b04047eb48c3875e1a7417044e397ea2a3c2718bfc8a83150485548c1971e0b145b948bf93f21de2300c3af0c0106b678e8e3b035a39c245ec33706562aea442ce3d035a39d215ec2bd110a0b5c57c45c38b861baa1acc359231a0bd245dc88d171d22e634e879c915b025415283c2912b2ec45c88bab07822c02448c5990b2217ca3d3c6850dad1bc618486f1060913ae2948b34880f112c2754197832e1fda1c4c389043503b6076916c857b0af459d433d8f561e9a076ccc9231502160768085067a4afc14c8609080e021c448890d18a522469b5898524be18dc3424407a58a43ac04391a300760bfc1848677080d0cf604280ed121a021c14b833d0b6e494444a433d81da0a5c042890d010e0cf40768297010a243495f8087055e22b433b8891111d22b604280ed010e243414b88ac9127224c5d148ada4be225680a8c5291270b145bf4407853248a42039141206a0bd2203c29905ca101c8c345ff8ebe13dc947450586f231ea086c225021a454c13c802a81db021428283e5010e4afc06f8f9116d64dac80a808f01da08ec2ff40ed9fb62c643ac80ec8dcf19dc42845ffa1d64afc043914300ae468c7ed82410bfe00ec598831d09bd141604288930b6e4b442828087257e43ac92885f308b24c7c34c8b1904a61b9c9a24893810a021c95f90eb08b22d4c1f2911716d64dac2ff869925662c622ffc0571fb609042ff93970e56442480a48878b26188a3c4c78917d502160428087034a438c8708fa907220dfc1c9934f163240b473f8b2d0a2b001c28a484d909a461a40ac007179a365c5b34515902a2bda289c5150a2521365f0888e902b2da45b7864f8f462d8a2eac2c716e114765828bc317761e8c5ca45158a2a0b0416c8a1a8a2b312c15f8a548a2727ec5e044e78ffa111a202c7970561100628a851308510216043889501090efe273916a810b021404383bf080209c420282990bee13fc62992c500fe09cc40a936b0baa1cdc7e784872351101620083bf010e0a5c28e4401810a0efc2008404886f435c3dc4405853221342024401877e0214202839d070e0a5c2008892877f021c1df906124210efe1df84370c9e4df45b5914300ae3f6c2cd803906020c240808ff700761dca327cb191fb64df221bc0850c9e10141df91ff075e021402b8039086d193e042840516320efc043808500ae40b459886230b7a10de7e78308877f021c04284dd00ce0d9c21b84612422150c5a98053017602fc2d2934f1632090486c8e7f110e193c5b083bf028229c2443c54306420c9c443872917ad10de043808526fa2dac1f29143202a10dc7ed85d90f6e2c6221bd0eb086e13fa44ad10118a50af657c82bd163d224e30c82230eca13fc804918308e21bd407f888e910b2be41608b1a909b015c7e7830909fe21348f188e08d4b3eac07f45d58c3e0c2417f8657111e1cb43cb86a50bb9101e11d8884810b17dc04380850846175443884271afa101c73f8b2d1d4517560428423010e) (ReplayFast.packedGroup 6 0x223c62987410c6e3eac2f44177841e039c81c807701e201fc03e80710abe05e40908425060d05ce27d903900fa17dc03b80f100fe01c42af817909f2137418485bd0d1a2c64425819e824b16f434681aa81e30a0c168807d00e2083c078812503ca02ec0b98181025e167c11185970be639fc48c417381ba02fc0f2807d00ee083c27884fb02e605dc19083250bb22f2a0bbc2270c7d05ce2fb8297055e39fc10e86211b6217e2092c0f105a201f403b8185041e039c10e854f089605cc14b8125012a106c1a3882282e70d9c26e84fb07a60eac1d6934d0bea0e7429c412583ce4512078c2d100ee061409080f1024a05dc0f2814b02a205cc38d8b19110e1694950870101ea1bba0bbc3ab00e2083c04a8181017604bc87185a4824b03c41d582d100fa01dc0388185041e033c27884fb02ea0f4c2fd85f70a1a1f2405d90ed0e521cac092823d21b239fc2038288824b02ec3ce40f185a201f403881850242083c07883af029e153c28687c9157202ec1958fcf024a4d14214840f02ee188c34786f082ef053c38c87150e1e186c1c6892a824b151c24b86f081e30b440c2812106320cac06e842501e21a243848177096503c618c832b084a0b4403e8077030a0d9c090841b01e2079c0a5815102e60454259871b16d640647c689490cd903c6225820f03021f24088800701e20492195c20f259d0c66168807d030a05d43e042d182621562167c5ab175506160c2828389f21b520cfd02d1cfe14520c2c185043a06946f1807d102906160ee820f0262060426e8de300fa34d41b383551a4a109420d81850c420e1c30f8619033e199433e82f9068e1d94692844b00fa17dc03b81e103be07743e285ad0dea14ac07f8e7f0bea0cac240839507820cba0cfc20f0262060427881210632063635484b0830b04c40c28227259a16920c2c13100ee01c40f081df041e067c2d786b10d1a196c1a84125961e2ff45fc8bf705a20632090c121024a15244524125841e0484092807700e204ac4a38495071a227a092c12b030a060c24a8ce8824304c420c81210f1a01f4261807700e2251c10784dd092a13e427d849d0906108c184838d043a0e741c3830501ce0b3c05f80c105ce450420e8e7f0a3a1d041418bb1022e049448b42838bfa3b6415e895f0729048614181210f1a01f42118077041e039c3dd87aa8507106421186bd07c21e3403e84c300ee251c10780cf09e205d424e80e71a4a116405d80bf0bf60e3418287ab05ce0bac8a082831cfe2d9c365842d080d0d46182830906a207b438a88868f1b083c8868185830a12740be43778f1a0ddc1ba8b5c81370254082809a8f8314345b546a9a2aa089c8ce820f08ee21dc3e0466d8cda2c6435449478936129c20cc42308311e065888946833f067c3c041aba16e2c640d545ab96f2336a2b1c5ab0ac525762d5895d03f628d24afc5270a522eda4aec5ab0ac62b2a3a4c7490ae11bbe37780a092b708bc85c495792ae282a4acc6150afd255e00390d3182524d60f881c712c1158e1018562906b2f545858bc90f462f3a1ecc83514c502962de83d9014a24d244cc2e1113125562a885550aae339a12ac2551d3d095e12b8e9e92a71c744fc436380420d8c14549519aae0e124a6c1d703ca047c0c0494b8e3a135240fc7350785197632b888e86b31cec5ec41c18446070204dc09b06b11016264840487070e0c83b46138c261972315c5610c551836264881e855318341544033805e00cc70e84231c4103e611380f881b7089406d44c7844a131a0e4c33503912526264904e87f701e41fd4003844a000a350c3af0d410b3611382cc87b313241ec4863874e218a43ac5bd10e920fe41f91f0890331d485041a3834612020d5c88725ae1d940d5435f85da0d7a4a3cc11180e149c58949458e6a238a4a1c3bd25220eea305c3350c1525061de83bb0e5644ba49fc00717aa28341638c148e3b07740f2871c8a5714ac49d493d831e42da425cb19110e21fa0d6c84b0395007e00f81ac92771cd4192424987ca09220b3c16702d237c2154c2a924f124de11791f0926b15b43cb8f5e8473435c11c873710491cee394873a8d733cd478686b70d723cda499c14f125f14ac41048f984ea23e2496c2f5098a0912495d29d0c0124a65798a6b06f22b320cac19501410fe63d984430c6a0fe2491cb451682138453240c9888a478c06441b18c2e1ff43d9401f8362007a490c8af088d23ee11888fa923f08c43dc491d80c6111445a491b9492329416d8ce2922b004c912409d83be111c04e49138c2e111a477c379247a23ba488c27511f907ae015861703d5240675881b31c411ffe1598999058a25e22fdcab90bf51a9606591628ba713fc91886a488ff12a4480847e87eb288451d40cb9fd21ffa063c5d3018e032c1fa47ff8ffe018c2c7920a921f21cc86049098d6a27e46bb490783aa136a482c5051d6106c60d881b31c1d240e385871103d1240673784b291ff2b6c16c8a7a91fb15b415548fb854e1ee247cc231005517562ea8b888a8b15140e648f783963f143fb48f58cfa223a479d1111eb123c660089f8904f209c65240619bc601846ee48c1844a08cc15380e8821308a40218225054a08c413a810883831c2c388867b038122d68478f6f22c5209e64f8827166903262218441019233b23ffcfe900c6))) (q (q (ReplayFast.packedGroup 6 0x18bc05b855718fe32d44b08b3903161d1c418885f0c850a460f4807118422aa20f4c1e70d9607a2129c3d10c52307a0f4c07111a20a641cd839d12c2239c90181e919322cd4294937683d34a14196928083cf01c44f292b7065a318403889e5065a3192095c071010a09742038175004606b45a983c308b234942f691170bd6089406d869708d2221c115829712c20c24180802717c2044432f809f04ea10a4116852101661d0c48289e5256e045c1968c650256153462841ad88b217ac36086c5035a19e20f1c7791dad009e03f83090602040436f402380e202140ba85ed00e601e422c80230042009c0f181e70ffa0bbc23c41e782ea008c98f81551961078e01386c70d821b140f384c103c6140444141e7804e22da0f0d11507f1008e038808500f201cc011802b02ea06b688b87fe83570b14159402380e202140ba807300f2008c68981eb196213bc45b417580e20214039807926c62acc0d58175004206b43e181ea835b3f2c0d58071010a01e4559817500420cf420381e116a601c448490fd035907867e58175035611645a98d2500e20214559802126c64d0c203825d09fe47c42db81e910e648c424284870522462c51c936326861be44518fc7070905d6559840700e202140398079005605d40f384fe82eb0c4c0f08071010a01e40d5825d1a4a35cc559934300e216dc6bb91e10df2228c44485cd26d643840038253130244b40ba4313956601c4042807900e600ac20390fd03cf1b8418941e1956601c4042807900e600ac0d58407079a078418990fc83c307845598071010a01e4039802b26b609cc0d583cd080e35dc8f08c310626173c98f90e109fe06b676b807113ca06b44e241e18356116420381e11aee47843108fab0b9a079c05943139aee01c40f492af0d690786038808500f206ac1e68ab300e600ac0f0847d03d32acc9a185b71aee21cc5ee41e18356101c03884ff1962478498f8ed7138a01c44f2821d035b4adc19d8ea2835703742259343080e01c4042825d00ce16dc6bb9359084a17340d588a321c606b41428ffb071e1ba437c81e90e860784189878f02e90c4e51380aa83c3438c03884dd09fe47c4055800700e21e520d6c071010a4d0c0d588a321c635dc2e6841b084a03749ac85b708ba3f2c06f8ab3080e09740398079128a078400386f90eee26040d6817509fe1c7444884da82eb3c4477f8e33036605d20d5cd770b9a106c2128071010a037422e8fcb0002037c559840700e601e40d5829903c20c4c1f6821d082d0fb65599363080a1c7448443138bca067401541ab87da18846bb85cd084a01c404280dd26b247842db845d1f96037c55993632686101c2ef8297100e23dc8708765082e183c0f481ab0de643c487e8e251d663b941da831303662b3c57283d1166d06ae12086f505fe06ac2d844178c42101c3b28d770b9a106c21285b708ba3f2c06f80dd15664d8c9a18071010a13fc2e986a108310fb63108d770b9a106c2128071010a03749ac845d1f96037c9a1840707da0a5c47b8ea5082e058220cc1e90ff633d437a44178ba643c487e8ea287db106c559840700e2021403c83ed0e3a103e87e84ff1d450fb60388085080e2acc22e8fcb083635dc2e681e10c4247849b1934300e601e43e4886d10061bd429f81e7843a1d920f0c07103c2079c30783ed07f50b762e4805105b9101e23085ff196e02ec22f800100e202140398079156600ac9a18cb70176117c6928217081e101c23b8416881f101c20f857b0e4e1932203c53d085110163f882fd08fd0f167888f150dfe3bfa1d7c08702b10e9e298846f112e15e439891e6872b2fec502845317f1020e009801b0105033602980cc871b0fc426c438b874e0e8c62b437b968e27ac16d8b3486ef2bfc45d8ba286ab1b74431435199222d221a3c0bf26d611e420241cb969e32f20dfd10d1bc608240df8da4837b08240e58123026606f2197c32f1c222212197ce651c6e06bc78f432b800e2fb49178c0c863301c43c742dda3420a7416e87ae860f0ddc65d837b16790c0e38a870f12b10b461148283800e0a0a157c4c500550a265ef8bee850701c45ed8bfd17f22a3c0448bfa82eb001c0ba8b0c848306a43c880b2847b001c0388a868443001c1628b0b06d62f220e1d27b15aa052455a41bd8386206c0de420f82963e820d5c38704f20a620cfc6a3111d06365808b490bc62d1a0c2c71304d105de67c823e82eb301458a4173a4ea0c22095cc6f089a31e2078d01124a101f636385f680ef1cec26d407185a203c403e8071041e04ac03b839b0ea101f6168807d0f760b4403880f1025601dc4504125800e484a090c4f102a20602078c12103ca03c403f80bd017604bc11080bf21c2314a090c20f02e605d40788125207201dc0b9807f0242083c098818103ce052c0a8870102ee19f4396827919ea466420f87f082f309e417a417787160c0c659853705e904960b9820f271605cc107817501e244ac0b986d501e2083c09890f9215a06040f3812482eb053c8a2417381e201fc10784f109f213ec81c807100ee01f40bc81750abe05cc10e80e702ee0ebc37d87c5084a06142de868d0eca186444783c5047609020c2c121031a0c0a0bbc20f01ce05cc10e903900ee03c403f807d00e2157c27d84f902ee125c24285bd0cfa1a343b286190836) (ReplayFast.packedGroup 6 0x10ce26e87a488332b644ed845315b5105e00f8922881b327c2298ca0880f3b6c2d98eba880b04bc86343ed807a1af404043d78c6a11042e785db098211141eb826116bd0f5e31a87b303ae130422283d726a2005a1ebc63507ae1102133c8b104cd0f5e2ed85cf04c10afe5228c3d057e2eb21e8d0b90bb6437a1e7c305198a454a1c7c70701a50dd68f882cd1ee90dbe39186ba86bf0eec8a783bc80db458c036434b8baa27ca09ac0230f9204d413843478b7a240a032c309004601fc7e4838500ca09e435942a988820aa4221426584ca0562197c4a90a124a6a110c22106dd0c7e0a38304862746cc6f29092832b001c3bb819485e31d3c26942eb83ae07940c042b984a61744125429d82b61a92148c5b91add096e161803b12422454489422d800e37420bbcbb111aa17d20b5c3e504b62d7c0b58f5f03ae367c7c8934f1fd208b40038fa90172095c5b3416b84b6367c5af8b1907ca18244518177010a0a54108816b047e192c1218e7e82d7021430483e502d63d0c39c854f1fb505de30488a302ed096e074822d963208b402881d91bc6001c12d8291053a3e0c909429d96d60854144429187ca231c80a82150f25096e1f2936b102908b620d8b5f1b3e08fc1168291269e096a148c8131f22075c42585b704a5096e67c825b08c503a603880e8851318248bc428180fe2032138c2610109094e123808519f106b67af8a08810f10942db81ad010e098402b85bd004e16fc129803b25a60202129c5bd0b7e12ca0f4c38506020bac1ad8772810f009c1298463010e07a212dcb5f04e23d72043c159010e44ac419837f22123fa45af4253804e08b67d48d9e83d3367c013c5b7035a009c212805100e601e40f485bf0b7a16dc2cb85930b1e1b44130861b083611742308f7d045a343412983a121da1c9c287847e84a7406423f422d80e209140d283a1015640640b08ea4804f014403980dd01be16fc2de85b70b2616442c786d107760984013830122fe192449691b305ca0c7418f88770c361bd422e84610eca22620f4c5bd0b7e23720dec071027e0212099c133008106b61348158832b07341978b0e82eb13dc98b416d846208cc1af85ac825701ec2b64123810a0562074c08501c902de27281ff086605b2028c0710109008e05b8071010a05d488b80790bda008c000845d018201cc6928b5301d21ffc02840e98002407436384ef093a32c49758305044e139a05bc071010a01e40ba85ed0046000422e80c100e608946928b5300a213bc24e8cb109ce344c975405180a232c422384e70cea1b5a028c155222a1ff40f540238046037c038808502ea17b488b840700e601441a58961027e109420d89350eb604fc1cf812303560fea028c023089601c404281750bda445c2f5825d0bbe03a402880b7035a46ec42387ff0a42137406f80dd00e202140ba85ed0bd6101c03980790836146c0958a670eb604fc0d581950f3506ae14b91bc82571d644598615081902de0388085222e01cc03c88e9084a106c28d8ae9016e18840038a98816f037c225807115e6352c1b3875b125101460de805102ea445c91c80e90046112c038808504ba177c22e8fcb025613249b5885b0c4a495c26e80b68257008c2ef8071010a09742038175222e03a422e8fcb083601e40d5812b09ba1ffc0f483d68357008c2ef805101d206f422e844b03560cb41168253237508b6011845d1f96106c0de80e900e202140ba807909ba138463181e9816e254a0dec02300e202140ba85ed0bd6097403c8ebd062a106c40f82e901b506b603886250c52189c9b5845d154904ae22592570c4a18a49b58c2c81d301c4042817504ba03a418a8ebd02561b2446182e9110504ae038808504ba47c46588175062a008c03c841b016e207a074c05100e205d488b8407105502de038808502ea17b42f5825d01b6182434b86770d021b5c384897311464dac14b880706c603a4180408d80fe161415c405180461174038808504ba05d42f58007019e01440468d5104b5023670c8e771d323a0414e808c80a33f2c038808504ba001c12380cf016e386473b8e9b1d323a0401b916f0b9201443c291a081d3037c06e8071010a05d42f685eb0cbe142417480d3264a12ea05bcd5100e202140ba85eb0bda008c212860901b6089405b829701d20c0433081a90d9212a2074c17500e202142f6822501be037412e807300f208b413a873f068d02de1f282f0804701c4042817504ba008c7e581ad016e03a40958071010a0b1470c81bd006e3a620dec2471cee3aa474d8e99232616d48a6412b816e101c0ba8023222e04aa074c0b7080e05d4011911701d204ae95b8e9e81d301c40958adb0eae02dc0338071010a0974203817500463f2c0d68b530786116469285ed222e17ac0f481bd05220c4c1c7836706ea0a241b7807f004e064c07482811f8d0e3e3ab8fef0282319a148c4591a4a082407380bb079e0d9c54e88110cce048c0b141bd80e202140ba80231f962d4c05b81e90eae019c12e8407035a0f0c22c8d2505220c4c12c839b03790c4e08b905116510a460ba80231f962d4c05b81e924b6188467141e989ba13844fc8ccc8257101c66d40b780e2021412e840702ea008c5a983c3222e177c095885b03d22bb40f481e70d9601c4148897f17da31646178acb19520a641c3839d0456)) (q (ReplayFast.packedGroup 6 0x19405a91bd20fe4914112860900ca01ac0ac88d901c20754497820903a602d48de907f085a3fec0018071008a230411980db17c23f0c072888b084a018c52f80ef105a02ac77f40b58c12019446c8ffb00e208941b381cf011a46f421684510cb60c0c41780e5089643f40558566811b0194304861b0169019600180710c1209ac11282970c42187c04680e51bc644342258425225a0194471892f27320f740cb4065852e023407290e1084a108c886862100d6000c03882250602034c085827305da223c15c9383021a1b442658064821b21c459683c482170c048a984a881a70234072829700060c0421284230c3e01ac304826904be174428484a8811b187c310829700d6000c0388023010a01e4069845d04e21b448708de70eca023414b8071010a08dc166830081a701c4042861f0c1208945a9892f00e2008c14b800304e201c40429045011b015c1128309060205e408088f912a101ae046910100d50236046862102160234069806b017e01c41f282b11f06443430d845d021a0492085c0d301c90236069806b1f161824069808d016b228c134816a811b112c03580b5000601c4135829704e6023409a83850b36042a09ac08d01a601ac8e88273089602d4038826b10ba08ec085c94f032d034e09a806b00e20214011810b017e182406991b301be01cc03c83b1016a000c112888703d21d9c3e481a5074209fc66286e10499034e038802300d6034c153827081a701c4042807300f201ac05f8003056208bc06982970f7207a4177830081a701ac05f82b1021602d400191bd110e16fc0ec90df01a606820ecc071010a08bc0398079201607640f483a1093233120ecc225257610a413f92f90dbe11dc89341a1821601ac0388085017e01cc03c83b10006089406382b5088a406c0f5809f201605543b280b304820d5c180410b80d601c40018609044a042c0388085017e18841f282b1045e08a401188c90505042e30d810a826b01c40468084821b0ec4304822504662304031887f09fe11c403b40d3899a031a04bc6e9076218e41e8845105e621fa046c06b04ea0a5c1d88003044a0c2418081010dbe09a412f92210b6e08cc117808d01a501ae304806b050e043482e80191632228c04b828904d219ba04bc07104e20914136924480d70a5c3f68297000601c409a808503b201ac04b85f7129e1b240dc835b0601025e035813500e202148868297016a000c04b9397000602d40868297026a01ac04b81a100e243847e841a180e202146f1828f06c2094c074844b21c2137474b830905ca04449c181a1042e0de415e4217973e29e45c18b9d0e8e09ba0d0c071010a009204bd39900e243844388e9721c2386415e81b31d4901ae038810d026a18241458085221a076404b821704d6000c05a829701d2112c035819784a60ce2035c5b70bee0f7403583c3070904d60cb8297000618241128301026a0bb40bc82690b6e220c0894135852e1824112828b0fee006409a910d04d2097c2db892f12a104d61808071004609c409a831d12a1065e14b800301ca0c041848179093a45b42144179844a09e415b410d8c420432089d2e504d1007e00f8007161d0436001854720ba0f9c922410b8e7620bc27f40b58c12043405a82970ece042c2128466821704dc2c540b5821a082430480b50a9243ba05ac0bf0762082403882251b4a09d404286df016a042a086c609032e044c14b85490872417201cc06304e1000e01c80f500e2021403c8073059616f48de8609045a000c11480430ca6036c11b82250466201c0868653093e205c17f802102f1043639987270e621824192810d094a14d418a410d8ca6089408686b3092609e40d0410d821a12aa192c427083a129c2478519062b090417f40038b7a182401c80f500e2089411480430006109c20e84230936129c247891d01261b54178929302e2105c76b40038b7a1824165831501b601c401c8085044a08cc40380ff01ea43848de807300f2000c34487650a7a1184214410d821a0bfa18ac65701ea4a6a165c5bd0c120894165867b0b590b2e388870b01fe08b601c822b80e2008c138403980721a242fb806196ea35da01cc5bd00c246f4341854300e210b4388870b1ff616f43048225087615fc01c84ff04c90186038826901ea4384072844b044a018431080250d12094c1df8332844f1ff4260419f8c0618ea0b8c44d022f01c40428023211201c4042802302e2045c2258b53033e190426d419f8d3e067a0f3c4d709aa175c1fb417183ce01c4042807308962d4c08b8023045605c4277822682e3112c5a98117017e0ad40b8422b889601c404281e700e62d4c08b8023045602fc15a822d09b2432c32c888e845b01c49578485090e11c451c422b88e211cc1158485090e28e2115c44b16a6089e036826083cf0fcc2258b53022e1a9c0388085064a089c8c18661111e08dc8f8411780e22794225811704564adc0f3833b138a08b45a983c2845b113408b822b03ce01c44f292b70676271418a844b010a2d4c11b82ca845743841c8844c8397311422941178396045c2268667089608aa0e5c07113ca08b495b81fd0396050c0118067000e3ddc22c87e70f3210cc0b74459a56e485c31088ec88a71fac66d444d800e3dda116c21d042a008c038822c886710cc87e422d9f2213fc87e822d1e25) (ReplayFast.packedGroup 6 0x446c2b78b2d1752148495441bb975a0b3c421886521f623341b883930a42148c1058ba8831b04f442989f7004a2eb45d882cf0c5606343b782d31a56210c432817727262e420bbcb670f7e405a09ec025175e2eb45d882cf0c5615440388b2d14f604f40c68589108a21043cc886f034a2ddc314817706fe09b45c288df0f961a4c7a981bb050905de5d88b91112a1ab489f413d804a001c5b3839721c100965d882cf173623cc0388b2d077e496c0c68025024a04f400540259736246401281768547001c5e68a05058e2fea0b3c1671c090a2e3cb901485131224449428791ae2e6a142c1f31f9909fe008802102a509be008826e81ef0c5c82b80f684f70cec6214279845e424413a882484df0084488425382ae060c03d84a0808b084c02240ad863618940569300832f0e74341830882a7247c43e412ba13e08bc39b825f0562054c09540b78a520f2a025c4e50b12211443786291092210429485510e9a0cd43e5869302820224919913f1ea6065c05b85c70bc21b64025424d8812112211dc247057e0b6450a422d82ae16dc36286c10bd60b84339866884571c5c24b841f0916109429e868903d216e49a18d771bca188c2e685cf0ba2134c220913b1dae43f49b8810d1541085e86f889d055107ae03f85ad05161bb41b141e9804603920ecd0150015072e344867082fb01d40be41c3a26e153443d8111008d06863e1925e833713bc992419787521d4a0bcc23111f905be139827b257905b625e896e804f009c4f483d882d701d403d802a82af0ec41d5800a826b06e4369411d8c2e110a08dc73b100904662da8860822f001c5ff410d929a0ac2085c3451265041e1d6836481271c9c04940658766019207fc03d20dd0386351838c81af13b41d340d383360d7205ec95d0ac2158a05dd0a7127502d61d888c0813f0a5c215408f844a023a02ec5cf00b9024e3998118804b112c049400b9542002c00380972485002e003924307360194003924300160e74652400b80ca2cd455087ff18a6027c29085290a4e32b464e9211004a403405e80bb00f21c9c36f84770015027e0328b35000e490c04f80b5012a13743d184f7195902d60038aa124860194650874700e22b1c59a81f3185a18a43ff8c53194602d4656845f2422009464c80ad017601e42ab89390e520e1c0ab8c7b241a315a04fc0071542490c0328ca10e8e01c45638b35013e328c05a86d5195902d61b48843070e21949c98c7a813f01945508b35185a001c921811d195a027c650874706ce0e1c63d86dd0e0a22043d28849004648ec695409f80e22b1c59a81f3194218a433286d10bbe008c072844b108d02561c38c7a811b13dc49240659542001c921809f00da019426e86d480db0e6c04b4065813e2a84629806d103201c4046806523d20cec0fe87ff012a21ac3f3879900e2484436a8025127202ec276806700f21ca40ab81c302dd027e550806d103201c4046806523d20cec0039243195a027c272925b24c1025e001829880db001c310924280cb2a8403680650a86421a032c56100da2a840039243073a0192036c68900da2a840039243012e027e1cd8064812f01b404b8aa1195a20643a58071011a07f405a82c5163a14a404f81cb1f12404c3f284dd09c2112c4328c3716a6432434d90d51871027e550806d195a206405a82c5163a14a40039243012e1d2c038808d065a30740328387013e309a05ac0071542490c0368097195a20643a58071011a1ffc6298b470a5202d49018065070e321c04fc18b013d02d62948f8920261374270844b199a41140728155022e008c03980d703d5027e15182df060a4cfc0888b530896152a04bcaa1000e490c1b3806580ca0a6204ac8ef103101b6550806d00460092021c2290086076c22a88b8811b2a8c1628ada80db1d7c55087ff000e490c629826900e601e413086450cee1d7c0388003242218644478533201a11841e681df0f5603fc14c848b0dea0bf41f7406b84264272022c4f90ef9009e0f981f503ee2762001c00300d61b52001c065004e46f4871804500ca009c8de806d00d6000c01186d11ff601c43048225011a43f439d87b6811b0aec01186d10326027c38a870f0c121d9c7fd8071044a0c0c300888b096a05c43e488eb1e1101b60228071010a019401391bd0a8e01140018065004e46f4046807900e624f4077809502e2182446c8fc120fe01ac01186d100e22d4c036828514be0ad44168f1a80db009c0468b53044a1824001806b00ca011401191bd00e624f4497907f0da201c404b8261000e01b427180b4812f1ba403c8609044a05b49b540958c122364112888b03d6349444e80971f850236022805100e601e42128065004e46f4001893d0c12108c035808d050a1ed41178233065e07a2046c05101de008c7c286d105a20982013c04500e202140358003008a186c032858f0b7e009c304808d0ece025446c80e1013e01cc01186d100e209840738209074209fc122908321fa0fe406940e1844a442436f834f096d025630488d91ff6089410a809500a201e419e810701fa12ba069c1711dad0236870806500d6009c30488d91f820194035861b008a000c08d858f0b2616fc013822b004601c402b8309060200ec08080f92346027c2148eb1125a12340b891b3116a0aa2022c08d008902d64c08ea2808b)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c016825d01fa023c02f81e503aa07742e8804d01aa06140ae92491aee4c9443f86551d51013609e8ea8805b023c02f8ea3005a056c8a480d4805b017c07e808f02ba07740ea825d030a0134111808b0056051401686650ba2027c2688ea10c8e053c3558d76829f2a0c74c409f84ba07942e892491aee21fc04f93250cc20c020a2c66504ba023c0f281d503ba17440538ea301aa06146bb86d71ebd04662f78f910015035618e822f0016466c7d485c0814f0a74847408b809a097470c808b000e37d474c80d502310136003825d01fa017c2e882230b76129c01f84910bde00ac25186ab01163aa46fa8e191d4a3a8406a802f014e1e0c3c387f910b205142c08d5f0099023e1b185d126d207740ea825d029e06140f283e5011e3d7a0b9c30526c60af40b98cc503590df61f28f5e86c717449b481dd03aa09740a7818503ca088c1b185b90ee216841bcc6850bdd0d8e2e8936906ee088c0ee81d504ba053c1b1818486ef17446bb4371a6c628e209ec5b900be17442f7914909a23dbc09e4365816206ba06bc53101ad0d8e27d86d704fe1df21aecfab03510d669168bd2827b458c09e86a48413082444f4307860e20f2160c25f058600f448a82c085c70c44171415583ae1dc202ec4410f6601740aa861686af16ec94490250bdd0d3636181da8693091c0924345800e0e5204cc7ad01d641c48684019893a0b0c2dd80010032102c42b80991962096a160c5bb0002185c98e41af831607443ec834c806b00d40d78344824b001c5b3835906ba0d5c1ac812500e2085404283bb02b2438c26e834906c60b04003839306fe20d21b1c071010a056426e8125042a0eec8718357000e2da45b7839306fe193c587435d85b222f21acc00717f50d5e7d4812486930694092424d8b9e06a41268faa865f43b490e4311a4fe0cec3c442e39586320a0c0c07105860d642e7890e82df000c80a410380e20b0c0a88f951f6a060402c8833020504ce1718882807301c422e803881e31174021802304be03c480081a5065e008c886804304be17dc1e180f1017e0aac13584610326112c1f2816f012e0d9c038896104be1cac312873704961b3c26e81330b5215c442087d306ee2a742e1819f111a0c5c1a4831115f5067e53b832d170104ce4b08b030e1a2efc5ce90db1725010e0118223026626142308de3045e1cac87680710086258419781930896172c31287370bbe16dc8f0842508361b3c316816109ba3a9490191bb105504ce22e85cb033d010e011842308c2172c104900108ba36948ed81df025a04cc021432f8c06008c399872b065e4a2c8df85cb0d090c0e3f08302869f1b34147869d0ee90d1e87e85c1248220b2029c0530891046e22381e509b1026601d84e90236016408140198022006404c8080868b0f6c3c1915a83db2a3c5fe8bdb24962fe204dc1ed0609016e02d809a867b0e4400543338462002a132c07104c90cbe2dc81a90be5071e34681c6806f00dc79c4325806e15aa18bc037227d0c5601b909683a300dc0e84303806e1c92179c03710a90bc601b884e84cb09c4132420d81f21c0a0e3c137073e0c22073c4dd117e1dda060c0e501ce03040b841998b9e1bdc9774177878e1a92071c2c3080901de3e185b91aee038c2d6403785e2346c01b930f0ff21fbc31e8076806f066401b80771a36154c2a88dcf1a6e06bc29688390fe611aa01bc1c702ee0bc42ce80370aaa15442528493093e145c28c87310e4e074c0ee90d512aa11745278cf305b646920e3d31b02ef167422d8037094a127c0bb80d7038d05de2ab8553006e129424f8763194e16742308a4b05b633aa06bc0d70e5205da0e3c59d0aae15540e341778e4e05da03bc59d0aae15542a880771996071e22d8cbc80ef0bcc18a8d311a3601dc0cc83031b7d0666212859c80ef14ec01b85570aa6154403b81c719a633044ca8d0303320fc443a41c78b3a0bcc19240778b3a0bcc2ab855300ee08340e38199062d01de1798ce9006e155c2a9855119a633044ca8d03033216f420a859901c2121403b4325841a071c0cc85570aa60c5e22d8cbe862b108c2ce4303835e155c2a98551167e2d144148b4285e700dc2538d5881c7181407142f18836167201bcd83006e108c2ca841d0b1a154c2a88427261e168c404881d10724c44296857d035e12442d340378b3a356468d8d83006e16d420d83df0fde1fe49878d6485db0ed41be42e38c22076a170c8b325650a061cd82808137017c11a809a838b04a47d9820707360712169c39106110b46345867b0ee10b3e05f822f23664dac155802324410b360eb81ac8597150c52d82bf8c42486a0d6c3e50359055e14a8080826b055c09a42bd82ae19aa15dc157071d0ae60ab83468133055c04c42b782ae0bc20dfc157037d09060ab8240830b055c0c242b582ae1e4a04dc157013507b60ab81ec8127055c049410582ae0412154c1570f910a9e0ab84ba850b055c250400582ae0012136c1570df9082e0ab83d28013055c00441ef82ae0b820edc15703dd06ee0ab81da8373055c55c41a982ae06e20c6c157035105fe0ab817e82c7055c0b1415f82ae057a071c15701c502ce0ab80b282ef435423791ee827b055c15382e2804b2eb4012813d13ee06345c8800702ed06360c682cf027a27dc1018853004a2ec431581bb0e92) (ReplayFast.packedGroup 6 0x2454076802706460be40be40ed99560e4427f89070775009e01380ed03561cbc0b340ed804e0bfc17a937902cd00761138077013a17443b5822700ee08ac08585cf0b9a172c2cc85b9003a0adc237811b2689007611380770bd60884115810b08522c6404e85d10b7203b41168915022a058c00e80cc81db173c2e582fd05f604e4093891302a603b414c40cda1fa44ec76b409d844e01dc2f5810b0262027420e849b06ae00040c1409d844e01dc1108b1926e217ac115810b26061d940d485990b7204c403885d10b9e17342e5859b0cca10a4116807b00ea027408681ab070e1cbc1ae816308021044066820b09550436214813125ba4dc4981876500e2177c17f829904820d6c3098165021a3ac426e8ae50dd60944567820306de46ea085c221044e01dc58c8239012e10942f5841b084617442e585990b72407c0d1810b03ba12ac0088157039a3ea400541dd8442089c03b8b190b7217ac80f8239012e166421184250836068c0858a8b0b9e172c24982ff02fa454c2189379121207541dd800a82fb07741509186821704c4085817d05fe10c425541a38442089c03b8b1904720a642dc85eb203e106c21285cd0b96127c24282ff034613e4895807b00ea1d943a0824083472c6417f82990bd6407c04b841b0b9e17342e5859b1516245411e8573035209040d1881706260bd211ec4ff2616028a11cc221044e01dc58c859b0b7206ac116825d0e5e0cf203bc0771aed08b611385b904be407c2e880778cee01da113c2c3004646fa110c2b90c421c6403f822c842f10d44674099861a02647ab41f38e8a07cc1b484e5097d071603882c3038a04a41cd820700ea0bac62e825283d71a5c3314117843a045a0f3c00717f6282483390f506fe3ea449f8b0f106a281c4dd8a0083c30c2432e82fe83bb424c4699090839b0204029846283770b141ac4157a6d6055a0d8cf45008906b6155855d0559067e2e78d768337338419d8ca0830320bc369413f921a4dc4870813e82e727d464f40d582e603520bec4f10301003e00782388183112c060414d829a05f20bcc00f02f10646264828a826b1a6409a418583fa09ea0b9c0a90479035e27680d6814b19f40524171876608820b3c9df0ef60fd44f087451ec90596161844b227610240b183e10851058e204819d08ea06c41f1842882bb3e9c1c8812482b719dc343877082a30e6c85540c9819239fa0a7c0e51a4a0fea00acb59067629aa008c00f002a0044359414784d60ce20a2c331033e2e3a09fc34b0c16144a09ecce314920b1c6204017802e09a412f85d104890486054800a823b097c1bb82688233001c4ab410983be058c175410382de091207fc37f071103f6178884081d702a419540d5800e451c54c40a987ca05ba04fc1910ede3b92016c09f005a107421185bf007a02a4222861900fe0f5c04b8299111e0204285915f1a2607ac08e409f805a109c211803d00fe000406a80eb014e4c0c36a85770aea027c04280ff151624540e987290e56015c2ee8153109903ae2118eb081ab127424d8308805b109c21185bf005a126c24e80d5003e029c69682cb237a03ac1f68057049103ae49e816f00150356016849b084e16fc49e841d0846222c22080ff09e20f5c8af409f8daa0fb2016c07f005a027a053c171227500b620e84230b7e00f42618001005a0d5c1168856813f109c21185bf013e34b44c886d50aee46f4166409f884e107421185bf00fe027c2538491079224f436880a701aa271412d87b3115e03fa06acf1b000e2ecc8958776814f1074211807101d22d4c260807303ce05c487e8f1a813f01fc00f834501d22d4c060817100e6075c0f08226803f073400f405980fe04fc896405380b2014a04dc56902620482049c15102061362047c24f02d21adc186833f0f9a1f3c075877f1eb6458200cc5bb007e008c00080190586215c016408b9c0a059c0b2405f8146111a02eca4719c20b6c651404d805a0f5c1ab86310f4d010e7b1913a805b01741ab400d808600b402f85d1001a022c121400d8086003401681e503aa0134047822f060a04141b8408f80860352026c043005a174402680930bda023c021800d005a017c0f2822f0ee20c141948536812700340ea85ed011e010c016805f03ca1744026822f0ee20c1433081470336029c1f18108809b07540ee809e808716e40ea85d10232174402185b90be5010e00685b903ca1dc42d085d104460de2006c02d011e017c026800d01160c7a006c09300860134006802d03ca1b5c0ee81d502b609b47af88a70eb23e4402f85d106120f3c39e84c719d21bdc2108444812707540068043009a1b5c01681e503ba022c1368f5f079e12ba006c043009a00b4047805f03ca17442f785bb1d46001c1f2830909c60c140ad84af001a454a026c6890b724b8a021c1250ba20a44016808b0ba201340499363052200b402f81e503aa0c14184810505ea05cc021800c81271744148802d03ca075411186c907ca0d34045809a809b1744267804d042e379c07e802d03ca07541828cc5063a041404982f503b64d8a07ec5d10521035601681d503ba174404fc1bb01170c74182404d8ba200b40ea81dd009a06ec18e8291060901360f2837c805b00b42e8894e805b09746fa802d048e174414884cf093a3aa474d80491d3216d44658e18805b)) (q (ReplayFast.packedGroup 6 0x2ec39a8be505be0aa40c4911c80bf43d4587403d8006014406e80df1006041c1fd403b8d1a000c2de807700a2008c844807300f2037406f807104c200ec04b821d070e0be40bb805f0cfa06441228cfb0bb21094230845d08361d940598769007a21b40ce90f1054d017e02880770076008c1308237211223d201dc02300a2098400185bd211201cc03c80dd00e2212c21292d71632118420d80390a1e091401d88e10b8213fc003805e80ef445c02880dd0016056c054405f8f023b9202cc01d00f900d6079803480ab13f4149894d0ee1014e341868b044207041388112809f46cc848843d04ee220a01ec063048a174c7d5403b80e601e40de80dd00b208240bf83fa804f37b40d98e06804b16ec970401f8dca1b8c441828e801304a4103814d113601ec3a84005a0ce0014012804f1aee422404e8009010e00ec00f85e7110e42dc31191bd0c0e3fa44458053004e075c1088055218e22c48af824506ea0ee40ca4027800a0274012801f0076021c85b86230c0e014c44591bd1fd2221c0278d77211200242f383bb1f1e1ca40138915218e22c4040803d0852017c0ef81e5087e105426c811480bf188c30390b7111646f4443805502ee0be425940279f1e1ca4002809d004a007c01d8087216e188c3038053111646f47f48887009e35dc84485e700f6009c02a915f0e3a04c47bc402785d603141068c5a800b009400f85e7004e0564091807104220b0c04188331f1e1ca43958093000a042402f4027804e4d42002d15f1f620012013c391077a1cac10881d703aa009400f88010586186430f894f01b6179c02f80271cfe0ac44718bad175e2cb41a589d1066a3a8a013d1e31e96423c41f8f6e804b163c2cc859b0b3e009c01287fd163201dc9ab87611f22036c1c081d7049901de013802516324e3c2fb88010b3e166c2c785e707220eec1de81d503ae1ca4070840f00aa176c0638e7f064e04fa02ac7fd0146139a013c03b163100962f3812526e2049401380e92276243404285f719f217dc59680251e65009e092821d08c5007e2f3801f004e015409290fb00ee118c197894f00e2445c001855b042a01440e78de3221a1ca415a90bf105a027a03bc01f0bce186430f80e92276253c16180db111e4dc404280a50d7219543288a9300ed009e00f85e7083a108c2df842701d20b0c092861921f6223c89d894f01b64dc404280270d72029667c8bae804f19542538651089e2a4c04590fd0e3d007e00380870076007c3038622803f013c6bb9089013a3704004803b0bce009c0608423007a129c24780c90172007c07a82f9014a252c2b481e68193438410a82f90b0d03060278d77013a002484480870076179c96b80a7019201c4870807900e60d9c28780c08193027400485e708c610a2004c4270011009e01d80c90bce013c231802681934224043804f007602742f3807121c2438c03c8073216e2c6431183670c0e222c05380c90846109c35c851b000e305c6078c0923ae2a6a064cb19216e188c303888b0bce029c87083670012146c003807101832fe45ff8a8f23ae2fda043c04f007602742f3858f0b7e16f404385b70c36002413080c100e2000c876855b0e521f6c03180a7068e3b5a060c5e7004e001c5fd83950d72046460b8c0f088a406c85a874707fa30241c186db0a222c3a027c04f0b7a17b4368404f9f22075c0ea911705861d844099357007602742f3804f0b321684303860303de21fc9c28449014e001c07381e68077186430f803b222e0b0c027403b8722187c2f3807f21c20eec1de912b03aa075c395803b26c635dc0cf86b50146030201dd0e1225602741dd81d703aa179c01d807f0c3e09c402b90c703c212e42ed90cb0183139c066403b813a0ef439583bb03ae44ac870807f0bce106c0e680a3007622c42ed81e0813b49240898761023a3e3c0eb90ed249246fc02785990b42186443f82a2809f036c00e804e80ab109400480e500aa061c20f8159121a060c2fb809d011644ec0648852813b23fc4ed4009813a151c2128187083e002440991170ec23e3c0ea81d705862c6444380c10f6644ec6e0800701ce3b5a060c7c30cfd002604e854700aa109420f90f5030e2c644438d7702160dfc0868009004e11141514009830e0ecc0678071000643b46928b530d7e08540dc80e90e52002441680c102be091c03c879d1dea3c9c16e8282821b2c64443810b1aee16942de82f9091603d485b810d1a4a2d4c074810f07f504360c3810d09e61ecc0bb82eb1161043689d800717f22ffc5f289bb161d042e6bb818721c20eec4a0802703ae2144151409d80aa107c212839111ca027206dc76103010156212841f091a015404ec187121a4dc41c8821d12820d7c0664077a1fa3b5a027c761009d015603b84a50a8e12342128187083e027488b87610dae25cc45386d10d9e0ebc09a92e70bda1a5c02a80db0d96078a04ed3231632169404e800321da03946928b5320160854074814f0e52057c13288c523f102760c383af004e13cc48e827104d101de2528547091a10940c3841f00e2204c1088b191f1e1ca439593871aee4b9c013d13b000e1ae45fe401d844e01dc2f585d1021602740f482c10442089c03b8b19021607a42f5822b02a202742e885cf0b9a172c2cd85990b72177c00e84dd093e121411680671516) (ReplayFast.packedGroup 6 0xfac1bf80c32211005e5ff888d17c9005622580428007003400180051d760a34213841d1c9a388476c8ecb1d3e00d476a848308063b5a001c015051a008c00683d5080e033c710806f00063a1200ac0e5001b0054310800c802b04940068621002a118418c8007002e007c00c8bea803f11840754019802a005c038801913020b3c012401988c201c400a844b0be2006427f884510de1f1c3cc8bfb005a005c54e836701aa02a4162817117a6420c01d8bc680333a8c5fd8015002e01c44c082cf0375005600f800d044a00542f680190d0218544174025802e002a00fc017001a064c0ec4017a0ce003200ac00d00324d2a006c06706ce00b4038846100660e44013803f0896005400f8387001a005c012802f13760b141a88a9d06a60b3c590911f14b900be038844b175e447c4dd8a58804f005c0068367003e00fc2258071005e009c542402f801a0132012c071005e009464b911f158900be53b8027a23e2eba012c071004a2ccc05b82e3059e30aa012c071223e298405b8311059e0b1454f400d801a005e0198391194a005c0168033072200fc22589bb1669005e0198391012900360388033070e005401f80390896003400b80b7058a26ec017802504be009c54f832d183100be2258033007e003400b8071072226ec00a82c5056602dc1c3801f084600e45b98145221a4cfc68a82e705f200ba00bc02d003e2c0400a802d0072097c013923c801b005400f802d00720034584825f004e0b14591400d86ce0054019803900e2003402b802504be0b140138017155d009e118802680af0d9c00680330722005400f8423007201c449385c30d120a248868d15267e0b9c017c2f70082068421b400d803e00fc2118461089601c454e901309ba1494006851f005e2ee2006c4dd08c200e4038826904be069c00688f0802b007c01f8033005a112c5d6821d00b6019c1b38387002a00945a38ce300e202dc4dd89ee802b01c42258057002a01cc4dd80711582447c649407380e22bcc88f8d0080af112c02b8a9d223e01ca033c0970065016e01f8033043a00b42258cb9167626ec6408033070e025a00fc01f00ce0694016805b007d007e16b80770bbe019c0d28247003e0a1a03bc2d700ce069465282d70066019c225802d007e0694038846112c21174275884726ee1c843129029206a31f2033c067001501ce230844b00e20d4405b8ce480cf0874019405b889601c46718b4715b6328419b80b680af01c45358af3016e2b3201fc033043a118464f803f08c22eac16b91ec807f00fc026c039023900fe01c825f0666009e0198025007209a4078825f0bd6040a012c03904be09a42f6842308c21a7411a910d267e20846f1802504fa104c013403388c2001c5fc8121042a33fc7c8811708c201c40038777005a2c3c0fc844b17f6430c421879f10821f4c2948033000e2f92019c1b71a660f0408882df115100be34491ca805b00e4016802f000e06fc8df890a805f0d24016c0390501009e09680a0804b22e40338040803f02fc0b7925f0c6e1b9a00cc039004a0064131862102490066310819303b61a0c01c83ff003e006411f40258326088c01285d10b6e0aea012c22305c10066123803904961d640c986831ff2253c3ac816f069d005e1968c24800b001475d8073093a006425180171d621bfc76c4019894e3b7200bc4a3094e3b7420e8491002e3c6c7988e391e5a3cac0d985030a5e20dc41d87f910ce357c2c08c72802f107424884a7002e1ae42c18867107600b200bc03f0922005c2538019004a3a7c35b8026805b3b5476c8ecb12021aba012c41d00fe380c77e8eef1c6a3c640b4802f042e3c5c02681990049005e25384a3005a4d5c36b81750da2006446d80e52436174403f803f0602072c09881270532086c0a9888f00b60ba400b402d800e129c2518077175e00c41348131026e015c01691f321c235f404b877715360c1c5f48ea313fe03bc7c24027800e0ed42c188690fa21f7c1a082ed02d2009a002cebb00e600cc24e80051dad01de3558076800b001435584dd094e01de35c80318b764b8a002c4dd05fa00145d788db0da1001617b82fd09ba088c01885d1000e35dc0f48973092207ac002888f243100c6134803105fa3b72018c4dd0cca006476d80310cca0bdc22b403189ba00c42e28ec1083a124448e403380e63aec019807709ba129c36886b904c22eba03bcebb093a3b5a019c49d05fa0bdc76b849d003200cc6fc8e9f1cf6023c7484033893a00647878e091de23a54019830d00ee1aac0128f2902da4d9203bc169013203ec2488f2e80e7091c75d82550986095a033c01101f101461148125000e0a8c11781ec807b0a140088182807707f40a08c1b01ed00e603880dd0046014401d800300ce00f403c84dd21121b44908841b0c32187c87e873b0e3a00e4416403d80ce137401d80230da200f2033c003007603740118067222e497c7af800a80db1a4c07e4067807a11840018051089601c4033862100da025c1c383670c3e1864413807315b2299456f87a3157d01ce0398a9d01564244005407399ba22b4048840f0f523192033c21d007b0144011908908ba1184001807901be112c0338071000e02a45fd800b151e2ff45e68bf917e6438c1dd90ed022e0edc8e083670e521c9c5ed88410fa6203c83c83fd007a))) (q (q (ReplayFast.packedGroup 6 0x49400a89f7058e2ddc3df815d10a6419c1c88fbf028e250a00ac01305b2005c092823b0f7e28bc7d4839921f6290c52489eb002a09ac59740158722250a009c011000e2fec6508017175a08ec3df8c8700263fa41cc8ce31f5243ec66d913b13762d1a009c0111942001c5fd8017175a08ec3df8c87148a09ac0038bfb1f520e6487d8cdb19c62d1c1b9818b20be26ec3ec80d9115500461d9801506f6009400882db0026338c00f80190e96006c100921b11e601941618021214640c466a852919b606c4035402180220b6c1d18065076623cc100801f0032006c0098ce30dba00541bd8021005200949018e18805308bc4ad90910642330c135813b06c9009e21e8882804b004406c80d10766007c00c82db0026338c36e801b0402486c479806505360e8c1618007031641b466d80250a4e335406b8829199a330c01381af03a209ac10f87e90aca485c312909104fe0114901402780220b6c1d988f300ca050c0a4801d0256319a012c6dd0e9600941d9829710164244901876d14d9009614c826b0c65006e1b6836b19c6071c5a340118766486c032801126f228ba009c3b3057d004600983b3243623cc032801b14920e742a3805306020c240c781010022054a00dc3b3002a0dec52287550026007436e836b004e006c012805d0676061425687e30cca011a012c3430d120c140e18529148643a416a869d22a5006e0088111076600541bd8a450eaa009c90d88f300ca153429481271486054c39b827921d2009200ac3b324360e6c8254013876623cc90d8065058600241bd8015002609dc008807b25560104910825f0306174401886c90266063426f400987360022009c065076623cc90d801b0c4229241619379145e005413a812f002600aa00ac065076623cc90d9379145e1884524836d0dba04ac5118a450eaa009c1d18fe9147a189c00a805d00521a4c1818c42802b00543b689bb1485004e09583b3058609ac13b905f0fa61f8c90b8029002600b41308233054a137c342810502f61b42016c5eb11060bbc26f401384d217b4009401b803601d40a9922102f1009e1d9820503fa07dc521801d13ea27aa012c3b300ba0044088921b11e601941d182c3004a009c00c820105b6319c536813706f60dac0c58c430fd21e840da80d103a20504098801c804f0ecc5118029004e04dc4f54027858601941d988f3243600440128a2f00ba1a4c934811103ee0dac0348c430a421f8c013812702a5009e312872b0c6e0c5c524839d10f21872012c273070e034c0bc82ae80470e7418082ff023e0b42010c2df06d6062c1a183b311e60b6c10080650dba44743eb87d90fa61f543e387e3242e0084536819b214a08bc4ad91b3003a3f7c00040218e960ecc90d88f300ca0e8c1618021009e480a010c2df248e319c8a984f5199a1a540a482f3015a074200fc3b324360e1c1d9806508da486a00ccc7b05b6321a00bc025243e008400b8007003e006410c87611e922fe2010c01708f63ea4011401fa752001c01187bf17f1006600b80250032001c7d48bf908c6321466e90f520ce0e441f48b4519be0dcc77e4017805e005c012856122760064013929f21ea419c7a48391004204f43948727077626ec0e9801f144e0d8401a82df00660b1c6338a1f19c1009e2b0913b0f7e009c55f90f520ce00b453240278ac244ec01c87bf08f643d48338391143e009c4a18b49273e339201cc7bf08f6314487a9067164e26ec635402f802e00942b0913b0032001c1518a8f17fa11ec3ee4017804a158489d80071f224bd43b081d7121a0f941518b0f1ebe419c9af826b002d00b64dd8ade804b006487a90671f52009448683911e920eec3a187290e4e07c40e9802d253e04f40108023005e007c513836105be00cc01a82c719c21f2c6334035944607cc5234033987e1f2c60e402f93761e8c27290dc805b42e44ad908d045200b456f8ce319ca337c0448c6a805b3fa413590b90452256c0168cdd190a2d1456c90e718c900b67f4826b12b600b4225841921ba406c2728161258e211442081c90fa6314482f8b26805b009c4468b49164e287c5324027957e322450f8c50804b3ea483390f50032001c151839517f22ffc58790b91fd2014413593571f22223407f8be48033001c8958f5520a61d7400c90f526e20dfc58782a3072a2fe45ff8be5273e3fa2011ccdb14860b1c61d402193d62d1c1638b1c803f321c51782c7184d00667aa875d0e86414c108912b1026001c9b8837f01360a8c5fd8bf317f228145ff8bfd17ca11ec3138b7b074a1b740368bda800b000412e80050032007c27d8182803f001490d8019032e000412e800b015e44ec231801d0116137402c830904b20d9c1c3891b003e2cd464f89bb18f5007e00f82db19b62d1c4dd8c86803f288c2838a42803b2b1c56d82db13b5004e0108013085e2e840a592eb0ee10066000825d00c10016231913b000a00740008edd04ba16d4231913b048e37e400080631d8201248e28f98800344ec231825f1f960004151800b121a4dc41c88f4907761ca40ea882d1dae0164076848705a50006231913b04be3f2c12380011d8239ec74f82c30bbe0a6c8c987b10fea0064306826f003e39340718075052a003c312872b0b963d244159203017a02ac3d384dd2375007e2358eba80330f9490d82b1055a) (ReplayFast.packedGroup 4 0x1600a921b0022006c00a800906f60044002801d146607ec00c8c7b00261d1c1b98017003e0054004837b243623cc00580110a52327c34490e92672023434b85ed02a9007e0098015002200142a38ca50e8e002400c85050a420dec519801d03f631ec00bc6890385002600a88f30016005c118921b05860e6c185929702b609d43c58258800b001400a88f30012486a002c0150022006463d800f18ae28cc90d800b00260dec0fa818b000a032c7f4830f1932326c05886270c4232943a38354800b0054479921b000a4aac00c800b002e08c4119800f04ee09d415288fb058609a434280e30da2137c0bd82ef05790016008801514660dec00c8c7b002e486c479800b04ba17b421780550ee2327c20680050b4226ec7f480b51949006600a800b26f2486a00bc01511e6098400a800b2172486c30688f30586220c34b90e90009003e00a921b11e6002c161822f0c1a003c923802704cd003e00a921b001623cc117826f0022005c2b0801902e6097c1cd800f218e151200cc019002a23cc095800a803300541bd8011003231ec0c583a5146607d4009805d0e9a23cc005895b1932189c058921b003a24dc64d81430d2200dc36e801b8c42329200cc0152436002c479822f04e60b940d64017802a23cc005895b000a46ca00ac013002e)) (q (ReplayFast.packedGroup 3 0x66005894d26f231ec109820f003208cc118801b04fe05ac01e401b84261cdc3128639193211943de80b1194a0d5464d401984de05ac12f401789ba0054008800b11e6486c004937918f6003c62b800500ba1a4c51984f9026213c464f840d19360b240a488450f8e0004114831b05be008c17f8ca5073626ec1bd4001a17200041304009802200540078c57000a017451988f3003a002464f840d143d002600a921b00120e6c2a04009802a486c0078005002e02ac00e805d0022315c1c58a3300260dec65281fb00164de463d800901a2386200bc015057d00261b986dd031605043a681af064a09ac3138fe91931) (q (ReplayFast.packedGroup 2 0x3ea45fc81ff01522f3488b8bfd21c62ffc3bb8bfb126243b439483670b12012c4208bdb06fe2f9436e8b2f03160a7c18a4001858600440098015001623cc90d8a33001e315c002805d0e9a00249bc8c7b002e25340e2837b03ea062c00c8c9f081a00044dd8ca5073a008c1688377070a4aac17788fb0531) (ReplayFast.packedGroup 1 0x400190e10016025c05440038002001400580a9052e0004002800b015202fc7f492110006003405380e4800b0004003821d00be00040388007151e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29419 : (runProg 6 (evenMask 217) (s29419,get4 s29419 0) p29419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4787,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,Z5395,Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R Z6824 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3878,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1069,(R Z4934 u120 120),Z1069,Z1069⟩,⟨(R u106 Z2163 106),(R Z5660 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z3003 106),(R (R (R Z7190 u18 18) u82 82) u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z5063 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2295,(R Z5872 u120 120),Z2295,Z2295⟩,⟨(R Z3198 u54 54),(R Z7640 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z614 u92 92),Z4540,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1528,Z5235,Z1528,Z1528⟩,⟨(R u49 Z2510 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4827,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1961 102),Z5439,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R (R Z6910 u18 18) u70 70) u82 82),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R Z244 u70 70),Z3992,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨(R u106 Z2179 106),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z7232 u18 18) u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4240,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1388 u92 92),Z5100,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2348,(R Z6075 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z7724,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1550,Z5266,Z1550,Z1550⟩,⟨(R u113 Z2534 113),Z6432,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3758,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z966,(R (R Z4863 u36 36) u100 100),Z966,Z966⟩,⟨Z2024,(R (R Z5472 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u24 Z2878 24),(R (R Z7038 u18 18) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4040 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),(R Z4999 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2203,(R (R Z5764 u36 36) u100 100),Z2203,Z2203⟩,⟨Z3099,(R (R Z7258 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),Z4328,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1420 u26 26),(R (R Z5151 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u106 Z2387 106),Z6152,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z710,(R Z4710 u120 120),Z710,Z710⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5310 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2594,Z6568,Z2594,Z2594⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4909,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2071 102),(R (R Z5609 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2958 113),Z7121,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4100,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1259 u26 26),Z5032,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,(R (R (R Z5786 u36 36) u100 100) u120 120),Z2249,Z2249⟩,⟨(R u63 Z3140 63),(R (R Z7279 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z568,(R Z4460 u120 120),Z568,Z568⟩,⟨Z1496,Z5195,Z1496,Z1496⟩,⟨Z2454,(R (R Z6200 u18 18) u82 82),Z2454,Z2454⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z749 79),Z4749,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5347,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2658,Z6656,Z2658,Z2658⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4796 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z5410,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6868,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z193 u100 100),Z3882,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1074,Z4939,Z1074,Z1074⟩,⟨(R u106 Z2167 106),(R (R Z5670 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7199 u18 18) u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4188,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5072,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2312,Z5930,Z2312,Z2312⟩,⟨(R Z3203 u54 54),(R Z7668 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z618,(R (R Z4557 u36 36) u100 100),Z618,Z618⟩,⟨(R u90 Z1532 90),(R Z5244 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2518 49),Z6256,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5451 u120 120),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4004,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1171,Z4962,Z1171,Z1171⟩,⟨(R u106 Z2183 106),Z5728,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3068,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),Z4252,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,(R Z5124 u120 120),Z1393,Z1393⟩,⟨Z2364,(R (R Z6104 u18 18) u82 82),Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7781,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z677,(R Z4638 u120 120),Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5272 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6464 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z975 24),(R (R Z4867 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4052,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z5006,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2214,(R (R Z5774 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3114,(R (R Z7264 u18 18) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),Z4348,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R (R Z5155 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6172 u18 18) u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u63 Z3267 63)⟩,⟨⟨Z720,(R Z4724 u120 120),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6603,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩⟩,⟨⟨⟨Z158,Z3849,Z158,Z158⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4917,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R Z2104 u42 42),(R (R Z5615 u36 36) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),Z7146,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4110 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),(R Z5048 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5826,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7286 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,Z4484,Z585,Z585⟩,⟨Z1502,Z5204,Z1502,Z1502⟩,⟨Z2470,(R (R Z6206 u18 18) u82 82),Z2470,Z2470⟩,Z3318⟩,⟨⟨(R u79 Z753 79),Z4757,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5361,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z6688,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),Z4801,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1906 102),Z5414,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),(R Z6896 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3902,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1079 24),Z4944,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 Z2171 106),Z5704,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R (R Z7220 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4196,Z459,Z459⟩,⟨Z1345,Z5083,Z1345,Z1345⟩,⟨Z2319,(R (R Z5964 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u118 Z3214 118),(R Z7678 u92 92),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4570 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1537 90),(R (R Z5248 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2526 113),Z6300,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z949,(R Z4846 u120 120),Z949,Z949⟩,⟨Z1981,(R Z5461 u120 120),Z1981,Z1981⟩,⟨(R u127 Z2846 127),(R (R Z6975 u70 70) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4012 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z4979,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2187 106),(R Z5747 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3083,(R (R Z7241 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R (R Z4275 u36 36) u100 100),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1402,(R Z5135 u120 120),Z1402,Z1402⟩,⟨(R u106 Z2375 106),Z6131,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3253 127),Z7823,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4676,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5276 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6480 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z4898 u120 120),Z979,Z979⟩,⟨Z2040,(R (R Z5588 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R (R Z7048 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4076,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1197 24),Z5011,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2230,(R (R Z5778 u36 36) u100 100),Z2230,Z2230⟩,⟨(R Z3121 u92 92),(R (R Z7268 u18 18) u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z545 79),Z4364,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,Z5170,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6186 u18 18) u82 82) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z741 15),Z4734,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5324 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6616,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3587⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z1046,Z4921,Z1046,Z1046⟩,⟨(R u106 Z2112 106),Z5645,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7154,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R Z5054 u120 120),Z1274,Z1274⟩,⟨(R u106 Z2272 106),Z5853,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3165 127),Z7382,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z591,(R Z4502 u120 120),Z591,Z591⟩,⟨Z1509,Z5209,Z1509,Z1509⟩,⟨Z2479,(R (R Z6212 u18 18) u82 82),Z2479,Z2479⟩,Z3326⟩,⟨⟨Z758,Z4769,Z758,Z758⟩,⟨Z1808,Z5371,Z1808,Z1808⟩,⟨(R Z2695 u120 120),Z6741,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4810 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1951 102),Z5431,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R (R (R Z6905 u18 18) u70 70) u82 82) u92 92),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z4949 u120 120),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2175 106),(R (R Z5709 u36 36) u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7228 u18 18) u82 82) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4214 u36 36) u100 100),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1366,Z5087,Z1366,Z1366⟩,⟨Z2343,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2343,Z2343⟩,⟨(R u118 Z3221 118),Z7712,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4578 u36 36) u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1541,Z5257,Z1541,Z1541⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨Z1996,(R (R Z5468 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u127 Z2852 127),(R Z7017 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z323,Z4032,Z323,Z323⟩,⟨(R u24 Z1185 24),Z4989,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2192,(R Z5751 u120 120),Z2192,Z2192⟩,⟨Z3091,(R (R Z7247 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4300,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1412,Z5144,Z1412,Z1412⟩,⟨(R u102 Z2382 102),Z6140,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3258 127)⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨Z1648,Z5306,Z1648,Z1648⟩,⟨(R u113 Z2569 113),Z6544,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z989 24),Z4904,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2054 u38 38),Z5604,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2952 113),Z7103,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4082 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2240,(R (R Z5782 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u63 Z3126 63),(R (R Z7274 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4432 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5190 u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6195 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z745 79),Z4740,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5341,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6636,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨Z1057,Z4926,Z1057,Z1057⟩,⟨(R u106 Z2119 106),(R Z5651 u120 120),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z2997 106),(R (R Z7180 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1321 90),Z5058,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 Z2281 106),Z5864,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3183,Z7583,Z3183,Z3183⟩⟩,⟨⟨Z606,(R (R Z4514 u36 36) u100 100),Z606,Z606⟩,⟨Z1516,Z5218,Z1516,Z1516⟩,⟨Z2503,(R (R Z6220 u18 18) u82 82),Z2503,Z2503⟩,Z3352⟩,⟨⟨(R u15 Z762 15),(R Z4781 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R (R Z5378 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z6757 u18 18) u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4788,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z5404,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6832,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z190 u100 100),Z3879,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z4935,Z1070,Z1070⟩,⟨(R u106 Z2164 106),Z5661,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u90 Z3004 90),(R (R Z7191 u18 18) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5069,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2300,Z5882,Z2300,Z2300⟩,⟨(R Z3199 u54 54),(R Z7642 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4542 u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1529,Z5236,Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4828 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z5440 u120 120),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R (R u118 Z2801 118) u120 120),(R (R (R Z6911 u18 18) u70 70) u82 82),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,⟨Z1155,(R (R Z4956 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R (R Z5715 u36 36) u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z7233 u18 18) u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4242 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1389 u92 92),Z5101,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,(R Z6084 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z7726,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6448,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z967,(R (R Z4864 u36 36) u100 100),Z967,Z967⟩,⟨Z2025,Z5495,Z2025,Z2025⟩,⟨(R Z2880 u54 54),(R (R Z7040 u18 18) u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),Z4044,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),Z5000,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2204,(R (R (R Z5765 u36 36) u100 100) u120 120),Z2204,Z2204⟩,⟨Z3105,(R (R Z7259 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4330 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R (R Z5152 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u102 Z2388 102),Z6156,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3264⟩,⟨⟨Z716,(R Z4712 u120 120),Z716,Z716⟩,⟨Z1659,(R Z5311 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6580,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4910,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5611 u36 36) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2961,Z7122,Z2961,Z2961⟩⟩,⟨⟨(R Z401 u70 70),Z4104,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1260 u26 26),Z5034,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2252,(R (R (R Z5787 u36 36) u100 100) u120 120),Z2252,Z2252⟩,⟨(R u127 Z3151 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,Z4464,Z579,Z579⟩,⟨Z1497,Z5196,Z1497,Z1497⟩,⟨Z2465,(R (R Z6202 u18 18) u82 82),Z2465,Z2465⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z750 79),Z4753,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5350,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),Z4797,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),Z5411,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1075,Z4940,Z1075,Z1075⟩,⟨(R u106 Z2168 106),(R (R Z5671 u36 36) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u90 Z3009 90),(R (R Z7201 u18 18) u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z5073,Z1341,Z1341⟩,⟨Z2315,Z5950,Z2315,Z2315⟩,⟨(R u118 Z3208 118),(R Z7669 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4558 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),Z5245,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2520 49),Z6272,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z4837,Z940,Z940⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4006,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4963 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2184 106),Z5731,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3071,(R (R Z7238 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z498 106),Z4268,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1399,Z5125,Z1399,Z1399⟩,⟨(R (R Z2369 u38 38) u42 42),Z6108,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),Z7798,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z686,(R Z4640 u120 120),Z686,Z686⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5273 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),(R Z6472 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z976 24),Z4878,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2030,(R Z5506 u120 120),Z2030,Z2030⟩,⟨(R u49 Z2926 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4060,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1194 24),Z5008,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2217,(R (R Z5775 u36 36) u100 100),Z2217,Z2217⟩,⟨Z3118,(R (R Z7265 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z539 79),Z4352,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,(R (R Z5156 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u106 Z2393 106),(R (R Z6176 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z721 u70 70),(R Z4728 u120 120),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3579⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,(R Z4918 u120 120),Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R (R Z5616 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7147,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4112 u120 120),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u90 Z1267 90),Z5050,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5829 u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z587,Z4492,Z587,Z587⟩,⟨Z1503,(R Z5205 u120 120),Z1503,Z1503⟩,⟨Z2475,(R (R Z6207 u18 18) u82 82),Z2475,Z2475⟩,Z3320⟩,⟨⟨(R u79 Z754 79),(R (R Z4758 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R (R Z5363 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2682,(R (R (R Z6714 u18 18) u70 70) u82 82),Z2682,Z2682⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4802,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1907 102),(R Z5415 u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2745 113),(R Z6897 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3934 u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1084,Z4946,Z1084,Z1084⟩,⟨(R u106 Z2172 106),(R Z5705 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R (R Z7222 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z470,Z4208,Z470,Z470⟩,⟨Z1355,Z5084,Z1355,Z1355⟩,⟨Z2327,(R Z5984 u92 92),Z2327,Z2327⟩,⟨(R u118 Z3217 118),(R Z7679 u92 92),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4572 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),Z5254,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),Z6328,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R (R Z4849 u36 36) u100 100),Z950,Z950⟩,⟨Z1983,Z5462,Z1983,Z1983⟩,⟨(R u127 Z2847 127),(R (R Z6977 u70 70) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4018,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨(R u106 Z2188 106),Z5748,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3085,(R (R Z7243 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4276 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1403,Z5136,Z1403,Z1403⟩,⟨(R u102 Z2376 102),Z6132,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),Z7824,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4680,Z691,Z691⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6492 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z4899,Z980,Z980⟩,⟨Z2050,(R Z5595 u120 120),Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z364,Z4078,Z364,Z364⟩,⟨(R u24 Z1198 24),(R (R Z5013 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2236,(R (R Z5779 u36 36) u100 100),Z2236,Z2236⟩,⟨(R Z3122 u92 92),(R (R Z7271 u18 18) u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5187 u120 120),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6188 u18 18) u82 82) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z742 79),Z4735,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5325,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨Z1051,Z4922,Z1051,Z1051⟩,⟨(R u106 Z2113 106),(R Z5647 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4128,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,(R Z5055 u120 120),Z1280,Z1280⟩,⟨Z2275,(R Z5857 u120 120),Z2275,Z2275⟩,⟨(R u127 Z3166 127),Z7437,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z593,(R Z4504 u120 120),Z593,Z593⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨Z2497,(R (R Z6214 u18 18) u82 82),Z2497,Z2497⟩,Z3327⟩,⟨⟨(R u15 Z759 15),Z4771,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R (R Z5374 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6748 u18 18) u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4811,Z810,Z810⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5432,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R (R Z6906 u18 18) u70 70) u82 82),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨(R u106 Z2176 106),(R (R Z5711 u36 36) u100 100),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3050 127),(R (R (R Z7229 u18 18) u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4216 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1367,Z5091,Z1367,Z1367⟩,⟨Z2344,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2344,Z2344⟩,⟨(R u118 Z3223 118),Z7713,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4580 u36 36) u100 100) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1543 90),(R (R Z5258 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨Z2001,(R (R Z5469 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2855 u120 120),(R Z7018 u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),Z4990,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2193,Z5752,Z2193,Z2193⟩,⟨Z3092,(R (R Z7250 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z512,(R Z4302 u120 120),Z512,Z512⟩,⟨Z1413,(R Z5145 u120 120),Z1413,Z1413⟩,⟨(R u102 Z2383 102),Z6143,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5307 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2570 113),Z6548,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z4905,Z990,Z990⟩,⟨(R u102 Z2058 102),(R Z5605 u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2953 113),(R Z7111 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4084 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),(R (R (R Z5018 u36 36) u100 100) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2241,(R (R (R Z5783 u36 36) u100 100) u120 120),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R (R Z7275 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4440,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5191 u120 120),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6196 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z746 79),(R (R Z4741 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5342 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6639,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,⟨Z1058,(R (R Z4927 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2121,(R (R Z5653 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u90 Z2998 90),(R (R Z7181 u18 18) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4152 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1324 90),Z5060,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u106 Z2284 106),(R Z5869 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3184,Z7623,Z3184,Z3184⟩⟩,⟨⟨Z609,(R (R Z4516 u36 36) u100 100),Z609,Z609⟩,⟨Z1520,(R Z5219 u120 120),Z1520,Z1520⟩,⟨Z2504,(R (R Z6222 u18 18) u82 82),Z2504,Z2504⟩,Z3353⟩,⟨⟨(R u15 Z763 15),Z4782,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R (R (R Z5379 u36 36) u100 100) u120 120),Z1817,Z1817⟩,⟨Z2700,(R (R Z6759 u18 18) u82 82),Z2700,Z2700⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R (R Z4789 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z5406,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6864,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z191 u100 100),Z3880,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1071,Z4936,Z1071,Z1071⟩,⟨(R u106 Z2165 106),(R (R Z5668 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z3005 106),(R (R Z7195 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4180 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5070 u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2303,(R (R Z5886 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3200,(R Z7660 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z616 u92 92),(R Z4544 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1530,(R (R Z5237 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4830,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5442,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z2806,(R (R (R Z6912 u18 18) u70 70) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z4000,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1167,Z4958,Z1167,Z1167⟩,⟨(R u106 Z2181 106),(R (R Z5716 u36 36) u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z7234 u18 18) u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4244 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1390 u92 92),Z5116,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,(R Z6088 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z7731,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4634,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5269 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6456 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,(R (R (R Z4865 u36 36) u100 100) u120 120),Z969,Z969⟩,⟨Z2027,Z5497,Z2027,Z2027⟩,⟨Z2912,(R (R (R Z7041 u18 18) u82 82) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4046,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),Z5001,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2210,(R (R Z5766 u36 36) u100 100),Z2210,Z2210⟩,⟨Z3108,(R (R Z7260 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4332 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1464,(R (R Z5153 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u102 Z2389 102),Z6168,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z718 u70 70),Z4716,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6584,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4911 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2083,(R (R Z5613 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2965,Z7123,Z2965,Z2965⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4106,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u90 Z1262 90),(R Z5044 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2261,(R (R Z5788 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R (R Z7283 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z580,Z4468,Z580,Z580⟩,⟨Z1499,Z5197,Z1499,Z1499⟩,⟨Z2466,(R (R Z6203 u18 18) u82 82),Z2466,Z2466⟩,(R Z3316 u120 120)⟩,⟨⟨(R u79 Z751 79),Z4755,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5353 u36 36) u100 100),Z1783,Z1783⟩,⟨(R Z2668 u36 36),Z6672,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4798,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R Z5412 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z6893 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨(R u106 Z2169 106),(R Z5702 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R (R Z7215 u18 18) u82 82) u92 92),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4192,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z5077,Z1343,Z1343⟩,⟨Z2317,Z5960,Z2317,Z2317⟩,⟨(R u118 Z3211 118),(R Z7670 u92 92),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4560 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1534,Z5246,Z1534,Z1534⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3726,Z35,Z35⟩,⟨Z941,Z4838,Z941,Z941⟩,⟨Z1978,(R (R Z5454 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u63 Z2821 63),(R Z6917 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,⟨(R Z1177 u88 88),Z4964,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2185 106),Z5739,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3073,(R (R Z7239 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z499 90),Z4270,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1400,(R (R Z5128 u36 36) u100 100),Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u42 42),Z6120,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z7818,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5274 u36 36) u100 100) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6474 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z977 24),(R Z4880 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,(R Z5507 u120 120),Z2038,Z2038⟩,⟨(R u49 Z2930 49),(R (R Z7046 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z4064,Z349,Z349⟩,⟨(R u24 Z1195 24),(R Z5009 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2223,(R (R (R Z5776 u36 36) u100 100) u120 120),Z2223,Z2223⟩,⟨(R Z3119 u92 92),(R (R Z7266 u18 18) u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z543 79),Z4356,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨(R u102 Z2394 102),(R (R Z6182 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z722 u70 70),Z4732,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5317 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6612,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3581⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3858,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,Z4919,Z1025,Z1025⟩,⟨(R Z2108 u42 42),(R Z5629 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7148,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,⟨(R u90 Z1268 90),(R Z5051 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2269 106),(R Z5832 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3163 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z588,Z4496,Z588,Z588⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨Z2477,(R (R Z6208 u18 18) u82 82),Z2477,Z2477⟩,Z3323⟩,⟨⟨(R u79 Z755 79),(R Z4765 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5369,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R Z6724 u70 70),Z2688,Z2688⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R (R Z4803 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R Z5416 u120 120),Z1911,Z1911⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3954,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),Z4947,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2173 106),(R Z5706 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3037 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4210,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,(R Z5085 u120 120),Z1356,Z1356⟩,⟨Z2338,Z6012,Z2338,Z2338⟩,⟨(R u118 Z3218 118),(R Z7681 u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4574 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1539 90),(R Z5255 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),(R Z6404 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,Z4855,Z951,Z951⟩,⟨Z1989,Z5463,Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6985 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1183 24),(R (R Z4981 u36 36) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨Z3086,(R (R Z7244 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z503 106),Z4292,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,(R (R Z5138 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6136,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3256 127),Z7826,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4684 u120 120),Z692,Z692⟩,⟨(R u24 Z1617 24),Z5302,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2549 49),Z6536,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z987 24),(R Z4901 u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5596,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4080,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),(R (R Z5015 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2237,(R (R (R Z5780 u36 36) u100 100) u120 120),Z2237,Z2237⟩,⟨(R Z3123 u92 92),(R (R Z7272 u18 18) u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4424,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5188,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6190 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z743 79),Z4736,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5326,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6631,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,⟨Z1052,Z4924,Z1052,Z1052⟩,⟨(R u106 Z2115 106),Z5648,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),Z7163,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1287,Z5056,Z1287,Z1287⟩,⟨Z2278,(R Z5860 u120 120),Z2278,Z2278⟩,⟨Z3175,Z7469,Z3175,Z3175⟩⟩,⟨⟨Z600,Z4508,Z600,Z600⟩,⟨Z1514,Z5211,Z1514,Z1514⟩,⟨Z2501,(R (R Z6216 u18 18) u82 82),Z2501,Z2501⟩,Z3328⟩,⟨⟨(R u15 Z760 15),Z4773,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R (R Z5376 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2697 u100 100),(R (R (R Z6752 u18 18) u82 82) u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4812,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z5433 u36 36) u100 100),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u118 Z2797 118),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3982,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),Z4951,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2177 106),(R (R Z5712 u36 36) u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3051 127),(R (R (R Z7230 u18 18) u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4224,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1381,(R (R Z5092 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2345,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2345,Z2345⟩,⟨Z3226,Z7714,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4584 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1544 90),Z5264,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2532 113),Z6424,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z964,(R (R Z4860 u36 36) u100 100),Z964,Z964⟩,⟨Z2002,(R (R (R Z5470 u36 36) u100 100) u120 120),Z2002,Z2002⟩,⟨(R u24 Z2866 24),(R Z7027 u70 70),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1187 24),Z4991,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2197,(R (R Z5762 u36 36) u100 100),Z2197,Z2197⟩,⟨Z3094,(R (R Z7252 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z513 15),Z4320,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5146,Z1414,Z1414⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6144,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z704,Z4704,Z704,Z704⟩,⟨(R (R Z1654 u88 88) u92 92),Z5308,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6552,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,Z4906,Z1006,Z1006⟩,⟨(R u102 Z2060 102),Z5606,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2955 113),Z7119,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,⟨(R u24 Z1203 24),(R (R Z5019 u36 36) u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2242,(R (R Z5784 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3128 63),(R (R Z7277 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨Z1494,Z5192,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6197 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z747 79),Z4747,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5344,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2645,Z6640,Z2645,Z2645⟩,Z3603⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨Z1059,Z4932,Z1059,Z1059⟩,⟨Z2122,Z5655,Z2122,Z2122⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7183 u18 18) u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),Z5061,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2287,(R Z5870 u120 120),Z2287,Z2287⟩,⟨Z3189,(R Z7636 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R Z612 u92 92),Z4524,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1526 u26 26),Z5220,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2505,(R (R Z6223 u18 18) u82 82),Z2505,Z2505⟩,Z3355⟩,⟨⟨(R u15 Z764 15),Z4784,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R (R Z5380 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2712 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),Z4795,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1896 u38 38),Z5408,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6865,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z192 u100 100),Z3881,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1072,Z4937,Z1072,Z1072⟩,⟨(R u106 Z2166 106),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u90 Z3006 90),(R (R Z7197 u18 18) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5071,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2304,Z5914,Z2304,Z2304⟩,⟨(R Z3201 u54 54),(R Z7667 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z617 u92 92),Z4548,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u90 Z1531 90),Z5243,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2515 49),Z6244,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4835 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5444 u36 36) u100 100),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u63 Z2814 63),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4002,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1168,Z4960,Z1168,Z1168⟩,⟨(R u106 Z2182 106),Z5727,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z7235 u18 18) u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4250,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1392 u92 92),(R (R Z5117 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,(R (R Z6102 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7777,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5271 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6460 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R (R Z4866 u36 36) u100 100),Z970,Z970⟩,⟨Z2028,(R Z5503 u120 120),Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R (R Z7042 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),(R (R Z5002 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2212,(R (R Z5767 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3111,(R (R Z7261 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z525 15),Z4340,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,(R (R (R Z5154 u36 36) u100 100) u120 120),Z1465,Z1465⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6170 u18 18) u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z719 u70 70),Z4720,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5314,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6600,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨(R (R Z1021 u88 88) u92 92),Z4916,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2095,(R (R (R Z5614 u36 36) u100 100) u120 120),Z2095,Z2095⟩,⟨Z2966,Z7124,Z2966,Z2966⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4108,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u90 Z1264 90),Z5047,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5824,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z7284 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z581,(R (R Z4476 u36 36) u100 100),Z581,Z581⟩,⟨Z1500,(R (R Z5198 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2467,(R (R Z6204 u18 18) u82 82),Z2467,Z2467⟩,Z3317⟩,⟨⟨(R u79 Z752 79),Z4756,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5360 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),Z6676,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4800,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1905 102),Z5413,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),(R Z6894 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R (R Z4942 u36 36) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u106 Z2170 106),Z5703,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7218 u18 18) u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨Z1344,(R (R Z5078 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2318,(R (R Z5962 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u118 Z3212 118),(R Z7672 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4568 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1536,Z5247,Z1536,Z1536⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,(R (R Z4839 u36 36) u100 100),Z948,Z948⟩,⟨Z1980,Z5460,Z1980,Z1980⟩,⟨(R u63 Z2826 63),(R Z6933 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4010 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z4965,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2186 106),Z5741,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3082,(R (R Z7240 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4274 u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨(R (R Z2373 u38 38) u42 42),Z6125,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7822,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5275 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6476 u92 92),Z2541,Z2541⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z978,Z4890,Z978,Z978⟩,⟨Z2039,Z5587,Z2039,Z2039⟩,⟨(R u49 Z2932 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,⟨(R u24 Z1196 24),Z5010,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2224,(R (R Z5777 u36 36) u100 100),Z2224,Z2224⟩,⟨(R Z3120 u92 92),(R (R Z7267 u18 18) u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4360 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨Z2401,(R (R Z6184 u18 18) u82 82),Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z723 u70 70),Z4733,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5323,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6615,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3586⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3860,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1037,Z4920,Z1037,Z1037⟩,⟨(R u106 Z2110 106),Z5631,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7153,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4120,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),Z5053,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 Z2271 106),Z5833,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3164 127),Z7346,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z590,Z4500,Z590,Z590⟩,⟨Z1508,Z5207,Z1508,Z1508⟩,⟨Z2478,(R (R Z6210 u18 18) u82 82),Z2478,Z2478⟩,Z3324⟩,⟨⟨(R u79 Z757 79),Z4768,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,(R Z5370 u120 120),Z1791,Z1791⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6731 u18 18) u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4809,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5417,Z1923,Z1923⟩,⟨(R u118 Z2788 118),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1111 118),Z4948,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u106 Z2174 106),Z5707,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3045 127),(R (R (R Z7227 u18 18) u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4212,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1364,Z5086,Z1364,Z1364⟩,⟨Z2342,(R Z6032 u70 70),Z2342,Z2342⟩,⟨(R u118 Z3220 118),Z7698,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4576 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,Z5256,Z1540,Z1540⟩,⟨(R u113 Z2529 113),Z6412,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z952,(R Z4856 u120 120),Z952,Z952⟩,⟨Z1990,(R (R Z5467 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6987 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1184 24),(R Z4988 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2191,(R Z5750 u120 120),Z2191,Z2191⟩,⟨Z3087,(R (R Z7245 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4296,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1411,Z5140,Z1411,Z1411⟩,⟨(R u106 Z2381 106),Z6139,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),Z7831,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨Z1629,Z5303,Z1629,Z1629⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6540,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z988 24),(R Z4902 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5598 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z7071,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R (R Z4081 u36 36) u100 100),Z366,Z366⟩,⟨(R u24 Z1200 24),(R (R Z5016 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2238,(R (R Z5781 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3124,(R (R Z7273 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4428,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6194 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z744 79),Z4738,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5340,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6632,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1053,Z4925,Z1053,Z1053⟩,⟨(R u106 Z2116 106),(R Z5650 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u90 Z2995 90),(R (R (R Z7176 u18 18) u82 82) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1320 90),Z5057,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2280 106),(R Z5863 u120 120),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3177,Z7581,Z3177,Z3177⟩⟩,⟨⟨Z602,Z4512,Z602,Z602⟩,⟨Z1515,(R (R Z5212 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2502,(R (R Z6218 u18 18) u82 82),Z2502,Z2502⟩,Z3351⟩,⟨⟨(R u15 Z761 15),(R (R Z4774 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R (R Z5377 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6753 u18 18) u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4826,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5435,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1132 24),Z4954,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u106 Z2178 106),(R (R Z5713 u36 36) u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3056 127),(R (R (R Z7231 u18 18) u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4236,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1382,(R Z5099 u120 120),Z1382,Z1382⟩,⟨Z2347,(R Z6064 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7723,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4588 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R Z5265 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),Z6428,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z965,(R (R Z4862 u36 36) u100 100),Z965,Z965⟩,⟨Z2010,(R (R Z5471 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u24 Z2869 24),(R (R Z7037 u18 18) u82 82),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4038 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),(R (R Z4992 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2198,(R (R Z5763 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3096,(R (R Z7257 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z517 15),Z4324,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1418 u26 26),(R (R Z5149 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u106 Z2386 106),Z6148,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z709,Z4708,Z709,Z709⟩,⟨(R Z1656 u88 88),Z5309,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6555,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4908,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2065,Z5607,Z2065,Z2065⟩,⟨(R u113 Z2956 113),Z7120,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z397,Z4098,Z397,Z397⟩,⟨Z1235,(R (R Z5020 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2248,(R (R Z5785 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3138 63),(R (R Z7278 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨Z1495,Z5193,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6198 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z748 79),(R Z4748 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5346,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6652,Z2647,Z2647⟩,Z3604⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1063,Z4933,Z1063,Z1063⟩,⟨Z2135,Z5659,Z2135,Z2135⟩,⟨Z3002,(R (R Z7185 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5062,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2293 u100 100),Z5871,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3196,(R Z7638 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z613,Z4538,Z613,Z613⟩,⟨(R u90 Z1527 90),Z5221,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3357⟩,⟨⟨(R u15 Z765 15),Z4786,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R (R Z5381 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2717 49),(R Z6822 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29419 ok29419)
