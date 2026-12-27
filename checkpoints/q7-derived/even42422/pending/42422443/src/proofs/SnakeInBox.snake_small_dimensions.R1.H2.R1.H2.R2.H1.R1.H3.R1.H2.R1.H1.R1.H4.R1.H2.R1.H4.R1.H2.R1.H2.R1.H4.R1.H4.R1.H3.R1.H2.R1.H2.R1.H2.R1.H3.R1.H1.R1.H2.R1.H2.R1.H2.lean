import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s12449 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 108858899480624) (lf 155653) (lf 155653)) (lf 103916399648939) (lf 17249050817) (lf 8855446074954330406990)) (node (lf 5570207763) (lf 14832722061) (lf 3162451) (lf 6375997488)) (node (lf 1319055) (lf 16644833497) (lf 927837185984806928) (lf 76969035464716)) (node (lf 7315267621) (lf 68727597867093) (lf 8855220874082240544808) (lf 108856349163556))) (node (node (node (lf 9463472261) (lf 103361341423676) (lf 9463472261) (lf 9463472261)) (lf 106115557187741) (lf 3293461) (lf 74773166325768)) (node (lf 14429642887) (lf 7584096337) (lf 3514795) (lf 972888576562495562)) (node (lf 6509830161) (lf 15101305051) (lf 1080977167783411728) (lf 76970377740300)) (node (lf 1071961176664227982) (lf 140754200477912) (lf 8855419032465845207080) (lf 990895278289027108))) (node (node (lf 92368171745412) (lf 96718788228421268288241696) (lf 3260709) (lf 945832893937762316)) (node (lf 6107389979) (lf 64327403610133) (lf 3219847) (lf 765686706262540296)) (node (lf 100067236438150) (lf 106389051217826615441096736) (lf 1134999473395925016) (lf 81367618846740)) (node (lf 1466419) (lf 1153060609606779068) (lf 9298023799943902789678) (lf 891806189405732906))) (node (node (lf 11745222795) (lf 5436399685) (lf 3408193) (lf 115461539381284)) (node (lf 121506840682645) (lf 8120901719) (lf 783712100156669968) (lf 891787497708060680)) (node (lf 90068884532267569981440010) (lf 8389533805) (lf 138546787287064) (lf 91262686642212)) (node (lf 1107989974220062870) (lf 1958111) (lf 1135007169977679926) (lf 120952453529648)))) (node (node (node (node (lf 1204357) (lf 7248412720) (lf 1204357) (lf 1204357)) (lf 1548349) (lf 17248952545) (lf 1080983764853276756)) (node (lf 14161240211) (lf 1802380) (lf 3424599) (lf 7248535620)) (node (lf 1237135) (lf 121510733439131) (lf 1116988373152940048) (lf 891789696731217932)) (node (lf 4093943821) (lf 8121147479) (lf 9150404808059149271080) (lf 120952453464100))) (node (node (node (lf 10134560903) (lf 118754504278084) (lf 10134560903) (lf 10134560903)) (lf 16980091037) (lf 3522841) (lf 1004411577682149384)) (node (lf 31337759285257) (lf 1728595) (lf 3482023) (lf 115461539659858)) (node (lf 15101075617) (lf 15101304989) (lf 1080987063388209168) (lf 990868890009862156)) (node (lf 3288719377) (lf 16980599003) (lf 9150666016837537234984) (lf 118753161936932))) (node (node (lf 9597722763) (lf 140750441922748) (lf 3506479) (lf 891794096455729172)) (node (lf 51131384569877) (lf 64327135043605) (lf 3539325) (lf 74771354386440)) (node (lf 22542605918217) (lf 123709890961569) (lf 1080959575597105176) (lf 765693305077186580)) (node (lf 102266796662930) (lf 1056887) (lf 1008901980485746734) (lf 990885382684278826))) (node (node (lf 26939175837705) (lf 5436399625) (lf 3522881) (lf 12818743332)) (node (lf 121508719730837) (lf 53332287332377) (lf 819747494782369808) (lf 74774038839304)) (node (lf 12483649674) (lf 16175194287) (lf 6420223628153316507676) (lf 91266713174052)) (node (lf 31339772715033) (lf 8658067577) (lf 1080966172667183162) (lf 990895278289027120)))) (node (node (node (node (lf 80273610948740) (lf 118754504278064) (lf 80273610948740) (lf 80273610948740)) (lf 4094124061) (lf 3375377) (lf 1117024657037197396)) (node (lf 10182981046451145187346) (lf 113813078204559) (lf 3244381) (lf 108864469598278)) (node (lf 2214830105) (lf 51133398294557) (lf 1116992771199516688) (lf 76973061996556)) (node (lf 25841409253391) (lf 16577650871) (lf 9150449844055423057960) (lf 103358120001572))) (node (node (lf 13355901063) (lf 516143) (lf 3473693) (lf 972852292678778888)) (node (lf 84628054144109948558278664) (lf 102158438002440724053245970) (lf 3309941) (lf 118755041206360)) (node (lf 1315073083908046852) (lf 778331) (lf 1135039055815114768) (lf 846753703007846412)) (node (lf 4362477609) (lf 68727329366077) (lf 819750795330633774) (lf 7248412708))) (node (node (lf 13624500363) (lf 614467) (lf 3506487) (lf 81371645861908)) (node (lf 85837127663780156267462668) (lf 119311441748167) (lf 100059182202896) (lf 747672308155727880)) (node (lf 31339370061861) (lf 1153045214564909216) (lf 1116992771199516696) (lf 81369229557780)) (node (lf 1458324) (lf 1007727) (lf 8855446057362144362542) (lf 93465736577066))) (node (node (lf 82209907356971112272592904) (lf 5973254153) (lf 3260741) (lf 105014769516586)) (node (lf 270363) (lf 8120967257) (lf 963862685005709328) (lf 846751503984590856)) (node (lf 7315267627) (lf 13577312605488510795824) (lf 783712102706954268) (lf 93463052107812)) (node (lf 66524816023593) (lf 8658034785) (lf 1080969471202066496) (lf 5369266224)))) (node (node (node (node (lf 4630618117) (lf 7248412728) (lf 4630618117) (lf 4630618117)) (lf 8389140541) (lf 3490065) (lf 9298239996915272777818)) (node (lf 1237015) (lf 7583965263) (lf 3408225) (lf 1004421477447696454)) (node (lf 2214797329) (lf 68725987057693) (lf 1080969471201902608) (lf 765688909715030028)) (node (lf 131403384971407) (lf 113643749955258445950812216) (lf 9150512894450206359592) (lf 103358656905252))) (node (node (lf 1677860873) (lf 1564847) (lf 3490079) (lf 860278797688422412)) (node (lf 84628054252200188107194376) (lf 64327135158341) (lf 3449251) (lf 666607514057605128)) (node (lf 100617059360903) (lf 1827035) (lf 864783491727163416) (lf 972854492574449676)) (node (lf 7583834161) (lf 114852675792889672121417788) (lf 864786791604420654) (lf 7785512996))) (node (node (lf 85771370446980) (lf 5839118407) (lf 3391803) (lf 12818350116)) (node (lf 121506572230805) (lf 9076798002144061472918) (lf 131948911722512) (lf 801715503818473480)) (node (lf 11342766217) (lf 2039977) (lf 1135020364117164056) (lf 81371645476884)) (node (lf 93696104730989123407757334) (lf 2105583) (lf 8855301946572114755638) (lf 93465736773674))) (node (node (lf 1204243) (lf 1663051) (lf 3457353) (lf 14965833776)) (node (lf 188431) (lf 136904298930391) (lf 1134999473395925008) (lf 666609713080860684)) (node (lf 7315365931) (lf 17181843694) (lf 7084333443002902364200) (lf 97859890708516)) (node (lf 11511308765289750265880) (lf 8657838145) (lf 9150666030031676768320) (lf 7248314416))))) (node (node (node (node (node (lf 155659) (lf 115454224498736) (lf 155659) (lf 155659)) (lf 138001394393259) (lf 17249018097) (lf 9298239990318203011150)) (node (lf 12013707411) (lf 1802442) (lf 3277139) (lf 12818677808)) (node (lf 1564833) (lf 1794139) (lf 95663149137936) (lf 76969572335628)) (node (lf 4094042125) (lf 1675405039932162132) (lf 9297942731852075089960) (lf 5369102372))) (node (node (node (lf 10000343173) (lf 945859283089244220) (lf 10000343173) (lf 10000343173)) (lf 16980091067) (lf 3326229) (lf 105012487651336)) (node (lf 14429905047) (lf 6510223377) (lf 3539297) (lf 122610042732624)) (node (lf 6510092321) (lf 139103322218715) (lf 1135020364117164048) (lf 891789696731316236)) (node (lf 8781505959233624260750) (lf 8389615707) (lf 9150566937645734903848) (lf 103361341259812))) (node (node (lf 92368171745412) (lf 96718788228421268288176160) (lf 3309861) (lf 972854491702034444)) (node (lf 12550643867) (lf 64327672045637) (lf 3375485) (lf 74770012209160)) (node (lf 1384489) (lf 106390194929471084095537184) (lf 864786790262095896) (lf 81369229459476)) (node (lf 11289920813158002606098) (lf 139104999932092) (lf 927837186387722286) (lf 93463857463338))) (node (node (lf 13892706443) (lf 5973270597) (lf 3440961) (lf 115455096930340)) (node (lf 103914654638221) (lf 5973401625) (lf 85767544340496) (lf 74772159791112)) (node (lf 102266259726474) (lf 1957999) (lf 1117015860944044056) (lf 91263223513124)) (node (lf 35737953558569) (lf 1958079) (lf 9150666024534118629430) (lf 7248216112)))) (node (node (node (node (lf 1138823) (lf 7785283632) (lf 1138823) (lf 1138823)) (lf 4362575931) (lf 17248952513) (lf 1080987063388209236)) (node (lf 14161436819) (lf 44535523139655) (lf 3359067) (lf 14966161476)) (node (lf 1564815) (lf 9224371956933029609626) (lf 1135002771930857488) (lf 76971182948364)) (node (lf 7315365925) (lf 8121147447) (lf 8855274917277769089064) (lf 7248150564))) (node (node (node (lf 11208302727) (lf 118754504278096) (lf 11208302727) (lf 11208302727)) (lf 532543) (lf 3375389) (lf 105012487913480)) (node (lf 48929945329673) (lf 50033618231379) (lf 3506545) (lf 115456506323026)) (node (lf 303139) (lf 16980353181) (lf 1117015860944044048) (lf 76973062094860)) (node (lf 7583703087) (lf 16980598971) (lf 9298239969427482083368) (lf 7248314404))) (node (node (lf 10403029131) (lf 1153027620231151776) (lf 3162419) (lf 945860935041040404)) (node (lf 85837127537679366701088780) (lf 1761367) (lf 3383707) (lf 74772159692808)) (node (lf 31339370061863) (lf 1153045214564942040) (lf 1116988373152940056) (lf 765693307761541140)) (node (lf 12685041813) (lf 1056879) (lf 1080959575597416494) (lf 93465736511530))) (node (node (lf 44533509398541) (lf 5973270537) (lf 3547567) (lf 860280998456541222)) (node (lf 8117288054694580748428) (lf 8120901717) (lf 837761893560287248) (lf 74774575710216)) (node (lf 3288686629) (lf 16040714415) (lf 6862945485923151052828) (lf 93461709930532)) (node (lf 66524279136297) (lf 8658067553) (lf 9298239979323086733370) (lf 103361341259824)))) (node (node (node (node (lf 1089541) (lf 120953527566384) (lf 1089541) (lf 1089541)) (lf 8389107771) (lf 3408145) (lf 1135039055815114836)) (node (lf 10182981044251920580612) (lf 1071978770998050958) (lf 3277149) (lf 122608834707526)) (node (lf 2214830097) (lf 68725718605853) (lf 1080966172666970128) (lf 76973598867468)) (node (lf 91277957943850287122169870) (lf 2039929) (lf 9298023796645367906344) (lf 5369167908))) (node (node (lf 13356032135) (lf 1581247) (lf 3490077) (lf 1004421473286946824)) (node (lf 84628054252200188107210772) (lf 119861130453138) (lf 3252619) (lf 630578717038575624)) (node (lf 1368103) (lf 778327) (lf 1135043453861691408) (lf 76973062258700)) (node (lf 3288670225) (lf 68727329235005) (lf 8855256906177794457646) (lf 7785283620))) (node (node (lf 1155085) (lf 680003) (lf 3211577) (lf 105014500835364)) (node (lf 85837127663781805736230924) (lf 119311441649815) (lf 105557411430416) (lf 747672308692598792)) (node (lf 26940786647049) (lf 942187) (lf 1080969471201902616) (lf 945837291111579668)) (node (lf 1540244) (lf 974959) (lf 9150666020136072118318) (lf 846770195682263082))) (node (node (lf 82209907429036952849072140) (lf 5973352457) (lf 3293509) (lf 12818251824)) (node (lf 270359) (lf 6510288921) (lf 1008898681950502928) (lf 74774039003144)) (node (lf 4093992997) (lf 111225898279995991998988336) (lf 8855220867485170778140) (lf 93463857414180)) (node (lf 66524816023577) (lf 8658034753) (lf 1135012667535818816) (lf 115454224400432)))) (node (node (node (node (lf 2483200005) (lf 118754504278072) (lf 2483200005) (lf 2483200005)) (lf 68723839311901) (lf 3522833) (lf 9298240000213807661152)) (node (lf 3691192343) (lf 5436465169) (lf 3440993) (lf 990900776048754758)) (node (lf 4362346521) (lf 68725718556701) (lf 1116998268757737488) (lf 801717702841729036)) (node (lf 855780147877691534) (lf 13872528070710259286072) (lf 1080956277062533160) (lf 891816085010481188))) (node (node (lf 2751668233) (lf 1581121) (lf 3522847) (lf 105012756086796)) (node (lf 1269787) (lf 46734814781461) (lf 3506553) (lf 666607514862911496)) (node (lf 100067236446375) (lf 1827031) (lf 1008898681950502936) (lf 76973599457292)) (node (lf 7583703057) (lf 140754468946140) (lf 8265006131814288850990) (lf 91263223595046))) (node (node (lf 3154255887) (lf 14362984647) (lf 3506491) (lf 6375899172)) (node (lf 103914386186381) (lf 1777753) (lf 136347495104528) (lf 74770549178376)) (node (lf 11342758024) (lf 16712081577) (lf 123151745450008) (lf 81371108671508)) (node (lf 93696104730988573316399126) (lf 2056439) (lf 9150449851752004452406) (lf 972870985248866346))) (node (node (lf 1543675923) (lf 12175328519692063694914) (lf 3162443) (lf 108864469516336)) (node (lf 86441664369572614215221262) (lf 15034163414) (lf 819750793317302288) (lf 666609713886167052)) (node (lf 7315218445) (lf 7986913395) (lf 7600842277067709333544) (lf 3758489636)) (node (lf 11511308769138242289688) (lf 17249050873) (lf 9298239982621621616704) (lf 7785185328))))) (node (node (node (node (node (lf 1106053) (lf 118753162035248) (lf 1106053) (lf 1106053)) (lf 7010609527555859234970) (lf 17249018081) (lf 9298276019115222040654)) (node (lf 14161191059) (lf 1654924) (lf 3359063) (lf 115461539381304)) (node (lf 1269911) (lf 104576584825608357357961242) (lf 1008901980485435408) (lf 846753699786424332)) (node (lf 7315365937) (lf 1675407238955417684) (lf 7084369471799921393704) (lf 115454224236580))) (node (node (node (lf 10000375941) (lf 972880880853516348) (lf 10000375941) (lf 10000375941)) (lf 12953559197) (lf 3424537) (lf 891817738707189768)) (node (lf 48929945346069) (lf 7583965201) (lf 3285391) (lf 972892974609006674)) (node (lf 12953329821) (lf 16980353243) (lf 131948912214032) (lf 945832893065068556)) (node (lf 3288719401) (lf 8389615675) (lf 8855446054063609479208) (lf 103361878130724))) (node (node (lf 11275411590) (lf 96718788228421268019740704) (lf 3326245) (lf 105013292859412)) (node (lf 14698111115) (lf 51132995510293) (lf 3391869) (lf 74770549080072)) (node (lf 26940786663461) (lf 106390194929471084095471648) (lf 95663149137944) (lf 972858889278357524)) (node (lf 12550856883) (lf 140754468700348) (lf 963865983540953134) (lf 945849385739485226))) (node (node (lf 11745222791) (lf 4765294601) (lf 3473729) (lf 118753631862820)) (node (lf 103914386137229) (lf 66526426882073) (lf 1080949679992307728) (lf 972852292208689160)) (node (lf 12483674283) (lf 7584210991) (lf 1117024657037197336) (lf 846767993437601828)) (node (lf 35737953558553) (lf 9445859000902036996286) (lf 9298239977124063477814) (lf 103358656905264)))) (node (node (node (node (lf 1204359) (lf 990907372917112880) (lf 1204359) (lf 1204359)) (lf 35738222026781) (lf 17248821441) (lf 1117015860944044116)) (node (lf 1220629) (lf 100949364644900102929465358) (lf 3391835) (lf 7785406532)) (node (lf 8191210140627507527822) (lf 1810525) (lf 864791188308672528) (lf 972854491231846412)) (node (lf 7315169293) (lf 16712130775) (lf 9150422822457658785832) (lf 7785021476))) (node (node (lf 13355786375) (lf 516155) (lf 3391773) (lf 122604673957896)) (node (lf 48932092846101) (lf 102158438020456222141603906) (lf 3539313) (lf 990910671653404760)) (node (lf 352291) (lf 1826911) (lf 1135030259721961488) (lf 76973598965772)) (node (lf 35737416622097) (lf 2072701) (lf 9298275998224501112872) (lf 108858899480612))) (node (node (lf 11476770955) (lf 140750441922720) (lf 3359031) (lf 972858889748545556)) (node (lf 85837127663781805736280084) (lf 103367511432038939215151126) (lf 92361661284368) (lf 972852292208590856)) (node (lf 26940786663433) (lf 1013431976714764448) (lf 864791188308672536) (lf 846758097833033748)) (node (lf 1540274) (lf 1056831) (lf 1116988373153251374) (lf 93466273382442))) (node (node (lf 44533509398537) (lf 5973352517) (lf 3178821) (lf 105014500917286)) (node (lf 8117414155484147122316) (lf 5973385241) (lf 864783491727163408) (lf 74772159856648)) (node (lf 4094042155) (lf 70926084186193) (lf 8855193845887406506012) (lf 93462246801444)) (node (lf 66524279136281) (lf 8658067521) (lf 9298086860234290741312) (lf 103361878130736)))) (node (node (node (node (lf 2483101701) (lf 120954064437296) (lf 2483101701) (lf 2483101701)) (lf 68723570860061) (lf 3440913) (lf 1135043453861691476)) (node (lf 10182981046451145187332) (lf 1071978770998018190) (lf 3318163) (lf 945864779774967878)) (node (lf 4362346525) (lf 68725987057749) (lf 105558753935376) (lf 747674511205515276)) (node (lf 96218744414351) (lf 66528305946681) (lf 8265069178910537269288) (lf 118753161838628))) (node (node (lf 1122313) (lf 1564859) (lf 3522845) (lf 74774039224328)) (node (lf 84628054252196339615170568) (lf 14363025554) (lf 3375481) (lf 630578717843881992)) (node (lf 100617059377319) (lf 778319) (lf 783718697226534936) (lf 891789699281633292)) (node (lf 7583703081) (lf 68726792364093) (lf 837765193840148526) (lf 118754504278052))) (node (node (lf 1946296333) (lf 1459212463387459588) (lf 3277113) (lf 12818186276)) (node (lf 86322065875085) (lf 118211661586583) (lf 5637341200) (lf 765686706665242632)) (node (lf 31338833158153) (lf 2040049) (lf 1116998268757737496) (lf 990873288056373268)) (node (lf 1499191) (lf 2105595) (lf 9298239972726016966702) (lf 93465736675370))) (node (node (lf 82209907429036952849072136) (lf 1477229061658427400) (lf 3342661) (lf 12818350128)) (node (lf 221207) (lf 66526963769369) (lf 1080956277062172688) (lf 74774039101448)) (node (lf 2885984269) (lf 13577380161132323012656) (lf 1008892084881096732) (lf 972870983906312228)) (node (lf 66524279021593) (lf 8657969249) (lf 9298122889031309770816) (lf 118753161936944)))) (node (node (node (node (lf 4630683653) (lf 103361341325372) (lf 4630683653) (lf 4630683653)) (lf 8389107741) (lf 3178773) (lf 9298276037806919712880)) (node (lf 5838675991) (lf 62128917192783) (lf 3473761) (lf 108858899685446)) (node (lf 6509830169) (lf 12839492374438441861204) (lf 1135012667535654928) (lf 76969572433932)) (node (lf 1071961176664260774) (lf 16712130777) (lf 1116985074618368040) (lf 909830483788398628))) (node (node (lf 92368171745412) (lf 35738222010417) (lf 3178789) (lf 105012756250636)) (node (lf 3959660571) (lf 64327135158293) (lf 3539321) (lf 666607518889443336)) (node (lf 95668787273862) (lf 1827023) (lf 1080956277062172696) (lf 765693303332306964)) (node (lf 35737416572945) (lf 140754468946108) (lf 8855301942174068244526) (lf 846770192460939306))) (node (node (lf 5301739535) (lf 13826056326) (lf 3350935) (lf 14965833764)) (node (lf 88521223348365) (lf 48934106603545) (lf 138546786795536) (lf 846751500763267080)) (node (lf 1400875) (lf 16644964520) (lf 131948912214040) (lf 846758101054357524)) (node (lf 855784546461073558) (lf 2056431) (lf 9298023804341949300790) (lf 4563861552))) (node (node (lf 1812111379) (lf 14698537163) (lf 3359055) (lf 5369225264)) (node (lf 1319067) (lf 16644776150) (lf 837765192095219728) (lf 666609717912698892)) (node (lf 4094042149) (lf 7852679251) (lf 783718699776720936) (lf 103358119936036)) (node (lf 94905178124558541550665754) (lf 17249050865) (lf 1080977167783460942) (lf 108857020432432))))) (node (node (node (node (node (lf 1138821) (lf 120952453726256) (lf 1138821) (lf 1138821)) (lf 9224227824150620029082) (lf 17249018049) (lf 1080981565829988436)) (node (lf 14161207443) (lf 14765605004) (lf 3408215) (lf 972880879981101116)) (node (lf 1269903) (lf 104576584825608357357895706) (lf 1080959575597105168) (lf 76970377641996)) (node (lf 7315267597) (lf 1675407239156768852) (lf 8855256902879259574312) (lf 118753161773092))) (node (node (node (lf 9597689991) (lf 7248412740) (lf 9597689991) (lf 9597689991)) (lf 16980123837) (lf 3490073) (lf 891787499385962504)) (node (lf 31337759301641) (lf 62128917192721) (lf 3457393) (lf 115455969452114)) (node (lf 15100813469) (lf 16980386013) (lf 138546787287056) (lf 972854491231944716)) (node (lf 4362477615) (lf 8255135803) (lf 9150593959243499175976) (lf 5369266212))) (node (node (lf 11275411588) (lf 106115624304800) (lf 3162411) (lf 105013293023252)) (node (lf 1286173) (lf 64327672045589) (lf 3416479) (lf 846751500763168776)) (node (lf 31338833174565) (lf 106390194929471083827036192) (lf 1008901980485435416) (lf 81371108507668)) (node (lf 12550824083) (lf 1056891) (lf 981880382318870574) (lf 972870983906361386))) (node (node (lf 13892968591) (lf 5973352519) (lf 3506497) (lf 7248535588)) (node (lf 121506572181645) (lf 6510288981) (lf 783718697226534928) (lf 990866690986606600)) (node (lf 11678343306) (lf 16175194319) (lf 1135039055815114776) (lf 91264834125860)) (node (lf 66524816023607) (lf 2105473) (lf 981886979388637242) (lf 945859281344233520)))) (node (node (node (node (lf 1204363) (lf 115456506216496) (lf 1204363) (lf 1204363)) (lf 68723839311931) (lf 3285391) (lf 1135030259721961556)) (node (lf 46731190542357) (lf 100949364644900102929432590) (lf 3490139) (lf 909835982755938374)) (node (lf 1318945) (lf 53332555816989) (lf 1080963973643681808) (lf 990868890009763852)) (node (lf 7315365901) (lf 16712130743) (lf 8855301938875533361192) (lf 97861903990820))) (node (node (lf 13355835527) (lf 516151) (lf 3440925) (lf 945830694914506760)) (node (lf 48932092846089) (lf 102157552558725185994768402) (lf 3277173) (lf 118754504335448)) (node (lf 417827) (lf 794719) (lf 1117024657037197328) (lf 76973062160396)) (node (lf 62125695688721) (lf 68727329366109) (lf 7084369475098456277038) (lf 118753162035236))) (node (node (lf 13624254603) (lf 565315) (lf 3424567) (lf 105013293514772)) (node (lf 85837127663781805736280076) (lf 103367511432038939215052822) (lf 95660598820880) (lf 74774038741000)) (node (lf 31338833174537) (lf 1153045214564941984) (lf 1080963973643681816) (lf 81368424251412)) (node (lf 12617924756) (lf 1007735) (lf 1135002771931168814) (lf 93463857528874))) (node (node (lf 82208726765350394861289480) (lf 5436383241) (lf 3227973) (lf 105014501408806)) (node (lf 8117414157133615890572) (lf 66526426865689) (lf 927833887449874448) (lf 74774038904840)) (node (lf 3288686605) (lf 62129722499121) (lf 9150341751067296202780) (lf 846770192460890148)) (node (lf 35737953443865) (lf 8658034801) (lf 1008911876090396736) (lf 108856349327408)))) (node (node (node (node (lf 4630585349) (lf 7785513008) (lf 4630585349) (lf 4630585349)) (lf 4362575901) (lf 3457297) (lf 9298239994716249522262)) (node (lf 85771907383428) (lf 6510223439) (lf 3375457) (lf 972886377539240006)) (node (lf 6509830173) (lf 53332555767837) (lf 1008911876090232848) (lf 765688905688498188)) (node (lf 131403384971431) (lf 13872528070710259515480) (lf 8855364989270316662824) (lf 7248216100))) (node (node (lf 22541666230281) (lf 1564855) (lf 3473695) (lf 74774576095240)) (node (lf 84628054252200188107210760) (lf 14631461010) (lf 3424633) (lf 630578721870413832)) (node (lf 96218610196615) (lf 1843423) (lf 819747494782369816) (lf 76973062357004)) (node (lf 4362477585) (lf 114852675792889672658288700) (lf 8855274920576303972398) (lf 120953527566372))) (node (node (lf 10537246859) (lf 1630279) (lf 3359035) (lf 12818251812)) (node (lf 103914386186389) (lf 9076798002144061571222) (lf 123151744958480) (lf 765686710691774472)) (node (lf 31339370061833) (lf 1974441) (lf 1135012667535654936) (lf 81371108605972)) (node (lf 31339772796967) (lf 2105591) (lf 864791189650931766) (lf 891806191956049962))) (node (node (lf 82209907429036952849055752) (lf 1477229061658411016) (lf 3424585) (lf 6375899184)) (node (lf 221199) (lf 8120901657) (lf 1116985074618007568) (lf 972852293551194120)) (node (lf 7315218469) (lf 13577380161132188794928) (lf 1080949679992766492) (lf 93465736462372)) (node (lf 11511308769138242404392) (lf 8657969217) (lf 8855446067257749012544) (lf 120952453627952)))) (node (node (node (node (lf 4630814725) (lf 891816087560699964) (lf 4630814725) (lf 4630814725)) (lf 12953559227) (lf 3277077) (lf 118760074371160)) (node (lf 14429642899) (lf 53331750412305) (lf 3490145) (lf 108859436556358)) (node (lf 4362346513) (lf 12839492372788973043740) (lf 1008919572671741968) (lf 846753699786522636)) (node (lf 1071961176664260750) (lf 17249018073) (lf 8855401018067335692328) (lf 103359462211620))) (node (node (lf 9195012228) (lf 96716463925156082222497824) (lf 3195173) (lf 891789698409218060)) (node (lf 6107144219) (lf 64327403610181) (lf 3187075) (lf 747672307484622856)) (node (lf 100066833784966) (lf 1843297) (lf 1116985074618007576) (lf 81367081975828)) (node (lf 62126769446929) (lf 1153060609606779068) (lf 9150449847353957941294) (lf 93463052156970))) (node (node (lf 5301985295) (lf 14362927238) (lf 3375425) (lf 108858027065380)) (node (lf 103914654638229) (lf 66526963769431) (lf 756690501989793808) (lf 74771354484744)) (node (lf 3959808043) (lf 7315742795) (lf 136347495596056) (lf 972858890620960788)) (node (lf 1107989974220161174) (lf 2023663) (lf 1080963973643927606) (lf 5369167920))) (node (node (lf 3422724115) (lf 14698504331) (lf 3457359) (lf 12818448432)) (node (lf 1319063) (lf 136354476007638) (lf 864786790262095888) (lf 765688905285795852)) (node (lf 3288637453) (lf 7852679219) (lf 8264925063722461151272) (lf 4563796004)) (node (lf 94905178124558541550600218) (lf 17249050849) (lf 9298122896727891165262) (lf 972886377069330480))))))
set_option maxRecDepth 524288 in
private def p12449 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ce6408817f0e71022604d8848810f0224043810c8f6f061c3db484987e2047417a88488817102c42648958816211a449c6e904ca2002448c2270491223e11b80ee911b08d4061810c90df00e44374461862a0ba42a641a3826a068a14ac36b00ce0a5222cc45908c120b6091882c882f219c20b80728273019409c81a0860b0c14039488b80420162263c36b098d222601c80b6910f008c01f4881896600fa23fc47f09390ede18a811d076d0b6605182d889230c541b943b785d20d0c24883b690870fac42144c780ce068213fc293081a131a062c27f018a0c2a41dc27d07aa0f64260c30b020e20ba21ac84d07ae0f6444043d1817a0e9421a80ce86e70d840dd82a707d620ec260849d07a20dca442c025008d220e0128058910304d40d0810903c121fe019825e898f019c263487d804612cc008487b89220d0a43cc42508c6064a2c2c1230b0921de3b580cf10eb10cc233487380ba01ca438c485092e0d1a437c09b016d0c160508304851b11f4146486d824a102c125486b805a00fa191c3a906460f02434c21b07da1daa433c31907d6076a431c0bd074a07fa42cc409069d215620484be88f311e424e485387fa20da425c03900e921261a38863016d13061fa84c1107501de01c82f300ee105c1a34845848212ac05b47b98632045c15381bb00aa20ec3dc849d01ee028403944c98ed620c40394435877210d426448438982076a41ac327069d12fe09384be8f73045c3dc4377811e03321b8c37707960dc2418c41908cd20b61fc876a8f7320ec42880ce8b0b0fe43b5884903b5132e05e80ce8957109c23340418966010224fc49f095512a62548074898f0dac0cf44c5890611c2260c3b90923124424c424d8466093225fc329069d12e6092884c8967009c014810c895f0a9c416883a8953106c256403d801600f2253c05d00e9129615c874e86e7124c1b944a1804a2112247c1ed106111ae115884a83d306c42c2418f8316063a0f1c1e903c50d1619b8858860f08ac42a42b188160de2122c331060d040e081883481df102407742318042210a0c9c22b048905861188192825b04b40b0422f823e1ee20edc32f0689076611781d8826308bc0ed412b825604c2120c22b048108fe115823e84ab093c12a425384a60ac2156c25305590abe12982ae851b0cd4146422d88d608b2234c46b08d110a62358428883711ac20d40fb894203ea219c4a108651176250848e8833128420c44278942109a222c45d0889124e25484a688ff12a423f4479895211e2244c4b9091111de25c84768923131c262448d898e123222cc4c708b1122e265848a890b132c242447d899611f222bc4cb08ad1136265844c890312942574455894a124a229c4a508a910ee2598490887313042294437897e120207dc43901f50c1621b80fa845b10ec07d41fd845a07f20ffc22d03fd0b3e1988304859b0ccc166428f86660b3a13dc335051d0946128827a86870cbc1a14341865e0d02126c129049920ee0908852874f0fe41d34833849e20ea060c22d01810ce611c8832833b08e40ce41a38472068a14ac33d0529078611b81e0840b08d410242d986760b6216bc33b05ad077611b81dc83bf08dc0ef424984660922185c33906150d3619b834c86970cdc1a5434f866e0d3a41fc237107d21963c682c90efd218e24d842589721092227c4b9089d218623984b090bf0494125480f884212c22edc06500c200422c2c1b3036a14622a8c217062e153221ac46b0869153609185508a6f06dc0dc84f4868f0cbc1a344b7893607ae25c84b683d307a40f5853903ce14da0f5c1f303da16120f4c1f503d607c42a641e383d2078a2c4c7fb0eb20aec407455581160ad22a8c32f07f20d0c424876a840f08d410341e983d207bc0f2858883d316440f485da83c7154429f81e30aa9070e04282b6825f04bc0e1418f830a063c380485d810a0ad2206c05102d1068611c81a0848f08cc0928246849b1034126449580320952239c49508e5108624a842090b711d4211c45d08452166206834e90af1034094824a84870fac11581230432090a42ac3ed0481214e19783f5054e0d1220ec44b08390d462068350889712fc2254351866e04a41a843a784560e9a428c499085b131c216484f8466101c126484d84660932183c0bf060d0a4e19e80670525212e1978123074e0d14424c467093f128424f43a782460912060c3a7018207f2077c129049903b607680fd01dd211e1b48378908b016406a80dd0219210e071805890830ec41c2440f881e12bc1c2483f8722028c0ef483d8016001c01f483b803a0b2412a441f8882129420f4839873612ee21384a1097520de1b38378906b040407f81a107be0782419c369034120c6117809b071607641cd844d099612d235bc831030205fc35b48318d66061c3674047809a0162022c047000a01121e2c33706a10e7e1ce839f07c90a4e1b58292833f08e40cf43c387860f541e2482f867a0a4a23dc4bf08f5111e25f84468907103c241419b8472066a416c077082f1274050c4a9082d027e04f80a10021092e119824a8f73016c0d680748987115c26584c28ed708ac12147178e321c5c0c687ca8e3306040bf816b0e3105ee380878b02f61daa386c7b50f0e061c38647138f721e340c387128e5b06340c0872c82f305e40c2818b0ed5) (ReplayFast.packedGroup 6 0x16400580610a6d011e1ec824b10be040402380590336002c09f4069833201a431e879102de20f410f81688c7b1acc03485bd06d619d431e877504c21c2a359c1990f2201a2334c1b9037614522e9c1b90376146a0ebc1710ed9050610081d0807b0084426803d0461038e1f9879a80d306641ec83df01c6075c42680ff00d2056c0b781970cd2059c100800b03be050214ec5d3035214ba034c1d7049a07a41b586b70d66055c14e806909e90a760ab81bb09e613bc14e870a8d671c0c3cb41d780d616f40ad819702dd038e0cc8771049a038c0ad86b30a3e0dac3258764827720640b887ce81c70f6442681e906d60404126879d0336038c32c80250402147c3c986cb0f661e9c3b387430f1e02a416481d706fe04ea3cec1e906d6093428f86b28ee301ac0ad86b30b7a065c3b2c76504de1dc22dec5bd037206ec0d584fe8dff07d42a946bf8a7a163c0f285868297055c0a586be82df1bfc0b7479b823621123b8c7710f55036e2ea81a90a61012e02580da8443196411080468eeb1dd43d54791907a008406d883d07c60f84010823111011dd60c387068c7b1c242c0c1870f5907a62c081bb035606d4273406b80d607a40dc863c8e171ec40c3870a8ee305c43b843bb864a0eea364c7750f2209cc13686c88f231e9c13886ca8eeb1b343d7826f0f511dce2d282f30a7904f6019813c8ed31ed40b887748e230e2c41c82e482df1ddc0b7871086df01841b747658d9e1b060b886c08dff061c0b886fe8d671ec431c8187032e192c385467187e6046c35946398f6205c43b9462b8c7209022c0c58109ea06942834581835206cc2c0454989b206a42a442d380620b4c12f45bd8b7a18aa035c67103d213d2034c06b0e1601a436540db81b60162382c1cb107d1ace0ec889b048111e623c83468a6f04fc0cd436f809a066a071c10101c6011c0cd428b84b20a3a11ec00f00b1066611e818502e2060c3c8876f009a059c0cb819906de14dc0c281710ede060c0268167032e1d940a5836b0f321e941ee83d9077a16ac2cb83af0f420a043ce879f05161e6c12e826f005a1b1a1b7c18506dd12de17884b7068d1aa61c5839a8ce306dc0d9858e86df0dbc3cf423d8f4608f40b681830eee01340b38199032e14de0ad802107c60f840e981cd0106004401484a0847b1e8c3cb823d07b209241ee83bd02da1ddc33787690296163c1ec81b50a6e19c2342c58f0b5207cc29e4675805a0972339c5ab0432163a0c1c673030a060c38846738e0a061c3d14671837613e410e84de825f01fc097466f832e04f400581668cd3065c0b2466187ba0f641de45378a6e217c2c7863d837613b203bc11900ed132608f84c885c30b8431e4601822e225a1dbc3eb076d0b9608c886e85bf0b7c1724521803604aa10ac21d0f7107f610a81fc892b0454434424f822e219a077c24f092901b611980ee80d701ac03686b285b30e4416c4049809a01240cf447f83b611fc13d434d824e0d3228fc5210a3e0a6c15286008a3f148428f82990a51148615182a1052e1482017c02f02190d3e190827d10760d3c07e810106160f74417446b87f211aa32cc04d02d10e9e2518469074d04be1bf812e85cb0fc408e887105c9195e07288848ca70394441464f8cde04aa325c04d02cd12be09084ae896f12dc1cd464786fe0e12207c40f08e1024e00e80931065191619b833b05f5024e0498474893f127c1ba463d87120fcc0f981930c73118c0f5839a8847080420642cb840205a2049c4230125094e129838305960e4c17e4473888611cc2ebc01f04a901e603c81d08963045443b441d87e6064a11bc47104a908d601281c9810a025a09dc07f003a024c20e812e80f304ec334813b0cb222b4322801d046a08dc0e480791146198415c837d09620e0c41984750846024c2eb8656896319cc258413b8c7a007c45688a30276191c0a386530c96193c15c86388ca704ec32381470c7a007c451812b088611cc419865305761aa2329c13b003e194a2ebc237046607b40f985d68c8f18f445686710c8d19ce23988328c8f191c00f88a30d0a0aec31c467182760514339463d8c7a19c433a4691857a0df44204671913e05ac3384653828e18e60958653088516f60d481b70b7918ae28c81a70a0d04ee09d86258cb222bc33a413b8c4a04ec31c46258c72229c132826f0d2104ee11b823902760564453862504c218aa457c16b0ce208d411c8164915b08d411b8083039122ae0df81af0b7122a6240838289a313440f384d2914f08dc11c88a580660502335c02d04bd194e23982548c73194c3358653113e18e2451c235046e19b604581c88cd719ac0b5866c914317e40f685d8913f08d411c889c901f024c4078382913b01340b1441f8036024c20f812a90bb0b4442e466f8902110231cc66f031a18e239cc37f07050b9617287389137113422f4749803e006c3a443b9874a0ee21cbc38905c20e5a1d0c405074120d61ff8834906320c40c941fd817a0e940fe434582520d12439c121053e21ca44cc12105460d1a431c21d02be218a44bc319019d1ce604e838905991cbe3d186f102a61faa1e8c319042a0f42393c087002102260f6808883b307b404d838b03b11c0e393871d03021c0a393c18d030e1dea2afc72f02fe1e5a173c2f305e20b9c2af470d8e1a1ce40c681810e4d)) (q (ReplayFast.packedGroup 6 0xcc41af8250846f160c328868d003a09bc13682610c6e1ac434f866b05a21aac15d82af090608da157c3310666020415745838d1a16242c186368b13008c130886b0d3d160e137868c84bb0bdc3884229836e160a019c03304b9080e11483c282d3080c0b440cf8226087402a80ce8b07047c2bfc2190ed515ee20188468af3047c0db820b0ed515a60c980f908c610942af42e5823e079443c82e48ac7101c25c4075823e20c403a455f8232222221dc3f508750dd61e9837488770484153834685ab0b54018825e858f0b1c419843b063d156e00885db0056068229bc3ef06e90f7629b81b707b914de29b85148a5f06dc2974537837214921eec6690be10f162e985f8858b0b143fb881505921d5204ac3dd07aa0de2048c4050789000604a8001012105d60b78174846b039c11a445b87de116a200c4011121028e1c880a2895710d43f1877b031a1c720bdc2610ffd05d60bd855b0e2e05d4395446f816e12ac11f443b887611ba252c537094a1622162c2c50eb20b0c3a742c5858e0b143fd455b82f605dc38b42e182360b822a7c1550da1150e40b82c90ead14ee3e38177102114de2c482bd05921fca27fc37d070913ae27587f109fe1b7a275c4eb09fe098437044eb89d61b8a29ac6e90a231b0c0bb86d48a13137c3fc450189f60c0427944ff84d209bc3f744fb89f609cc13686de89f71b8c13887f08567083415944f989f20bc4179853e89f314ec17b85a689e72014372826f0fe913c63a280a90f2913be38382650e1113ae13287fc89cf224c3fc42eb8e16060439b817f0e1505ce0b982ea89bf1efc0bb877e85db1e040bb87c082f320243e181770f0505ce0bc87cb02e61e2a175c7bd0fd605dc3be42b3817a12c2043c08705650b9e17382ed0ab60bac2b144a5894a1d4a268c3a3017e0c4c16744cb864e0a22261c2f705c90ee617b803901690dde18d8376835b22ac2f881ad0b95048e09183468117022c15b4105838a041410341e78716079c1dc44bb804200fa25bc4b709a207cc0f6850c896f146c26d81e50a2111e609383c485db0bdc176438986320e2213ac47904e909061f9824088b70fc41f985f687730fcc31543b78a9e079c2a9410f821e228214bc4f3052e13ba147c28f0d9d03060e080c0820b04140ef42ed85e60bb4306400f801e025a059c08f06360fac17480b2874b0e9410983b681e70c6443183b908b6061c21980f281eb03d40d481b70a850ee610e886309860ee20d3c1a70a1206dc2df41a78352069c28d41718e7a05c43a341f7863207dc30044978bee06dc294448f830205fc37e447f82e21dba21ac7030abd0f8e0c0816b0e950c1e112885680b3023c08d821b06360c1c2318467084a10cc02c42d781fe0b5a1f0c0fd049502ce088834309361264212842d00b3016405941298252213a081c435026a040a1e8c02100850f3e1e78638842308440d485ba86170c9418543cf83020f3a1b1c3630ed10f3e3ec816b0f610e2643d83b886c705ac0c087da851f05ac36b416f8e3205ba108c517034b069c28240f5899e069c269405f811e011a01ec05f06ae00f202fc03d06d2017c030c06101ea06c40d284fe81eb018427381a709d901860d981b7035215e202fc03d06d20d541c4805f034a133c28481f5007600f41b483550a120d9c280828f0a16018414b80f480c30924270806101eb0934282406187d20874088824f0632212425b849901ea0f3c2168843030e180202fc389099a00f41b384ef06d2139c1aa84f70492137c1b1828f04220934279829706320fa402f8111049e018424b847f0112115c12c83d080c30fa410e805f05ee0444127831900c2126c24b847f015207ac22b82590d520f4643184f109d213ac1ccc1c5107d0e2601e824906ce0da40d481b30a6a15ec2b4811900720a6c02e805500e2028424e8369049215a41478211049e09342bf436b825220d2030c3eb0632018423f818702fe09943d5428f844e1982124c22510d908462c181a909f107de4288342833706ac0dd8508833306ac0dd84fa832f154c0db84d8826f0bdc1768610821f07cc0f285e281e30bdc04e80f081e7045c10884ca81e309641c4828e81a70bdc0694069816e12ec1cc403d80d200f4078836b0e3216f4066819881e301a401e818102fe1ccc39b826f0d6e19d413087348147028c0f040d387de123a068c01f025502e6006803e807b00f403480b901a206040b580d30c961b5c3ec826f0fa9034e068836b02b609340cb851f0fb103461ec8791107a217c44540b9807a01a406885bd06d605ac0c0815b032e04dc36b87d504ba02e2068c02107c60f843c8803f107a009c01484a103a5033610f8164817309943eb404781a203c4069403d80d200f4023814503021c640bf866f0e2902d605c80f30169016607a80cc808f07a41b5806b07b20924126884d021e0494104806b043e089c0238059030205fc0dd84eb09e613e41fa83d0833305f409dc18102fe1cc201ec03d00d1018618c824f10a2034a023c59709ea16ac2c5856d0b4a060414f83a50632210a01ec06b07b2092442680ff07be07a4080821f0cb2011c0ef81cb03aa00f4126836b0476147c09d806107260d72023c19b008e001409f413b82a2054c376406180c204ac0b5874880c3110422981f7027501660da81bb09bd011e02382250442) (ReplayFast.packedGroup 6 0x6d6017825e82ff05fc2c04185851e0604360417d82fa06cc0da84d8830700e427a417d899a06ec29e413b86020b9c386410f82761af405686f6809f043c02780c302fa06140c182f5037107662f8855d03ca177a0e4c51f05d505c61f18170832b019c0ca851f079d071e1188207097506e60ec844d096a116c35440d3826a04cc0694183892e06e40c1419787b61dd2069c04f021e030c17b817d030a034c0ec809b0a321144213855e830b14340dd85d8830706ec28b417d801a08240db81b9038d05b641f82fe81571d6c37780ab103503ce27285130a5214c40798506821f043c0dc8196827702bc054875e821f134c0dd85528187043c0dd84b6805b12dc0f981ed035216ba015c3fb077900360c180c3009a00b40be813b0056131c445800d0a3e05b419c400d804212fc1ec84bb001a156a015c183005604ea0bec17d0f3e06143d8413b82fa07240c2813a83931b3c3d8826f0f55030e0be80c304f5060e0c1817d830205f40b587d302fe1cc401681c9103a131c10286f104de2082102c675103e098441041c98472065401586f10e5e2074026826504e2207c41283a705a6208c0e4875d05760342015c0210055071e1e2850e82db019425d40c382da0eea016c3b7005a030c09dc6c70f3e09bc3cc40c383021bc4410826f103900b61e5864b03060f2c1db813b009a058c44580c3040a0604410802d103e098440e402d838e00b209dc3b702750f2e1e583b704f50f2e1db816b03021f4a1dbc16d02fa0edc1ddc1850eed0ede3258042876b020c008439f875e0ed43f640eb818603aa1a6c78d0e5a205a19ec70f0f6e1e2219dc3d707be0de2087c10f076e0d32176c2ed10010cde3c487c902ee204a17dc48f0e8e061c37c42af8eae1cfc0c686fa82f30f3c0bc4297852e0a6c151859482470bcc1518122820b071410f8104855b20fc452409381260ab405780ab0e810ab636280ad0d71024e27886cc805f024c017404181260102135c093073d021e049808684d3024c446424b812621f2103c0930965072604984a0825f024c1f2410d821a024e04981c9025e0cdc19d833d0cea098413682fb0d31024e32286a30392098c04941c98d1619e40c0865c825f04bc16d833706760bec0e4412f825e072615781c8825f04bc15782070c5104be135827301270abc3494015802a0554156407f906611b4225807f06fe04bc419809308e207b445441c983921a62103c26b040d07260e48633040f099c31641c984d609a435140d188e60342002c005039101c608c807083cf046c0f34105840e04140ef83d504950106010804082c30b0c1d7840f04a9057e0af805b0892119c0b083cb0af10a3602a8416819f0ea41dd4031885a033a017c031005d0146028816680e701cc1e5828d08210a4e09e829300650f8637b882904de20aa038c05d013a00e412c8070853b046401c84a90a6d066e0cd829c87a70f4c38943db82fe060439943d382fe060439d4377823611ba196c11706ed07d608b81f486270474196414784360c4a0a2c145028d0c2e1d4830a859b0cdc166409185f202421c4c04d02d1004e009868086ef0fac1c4411182220dda079c3eb01e5038e0f980e280ef0a8c03b43c983da130a1e2c1e50ce1053e19787610ef6053c361432387fe0c8a125c0ff049508a61f6822885170a7c2c2427b88fe1e8a103c3db07ae087c1f0820684b3096423e848504f60f4c14543a785a221fa102c64b0409048e1fc8122865f051c19743a1887210fa1a1c3eb068509761f7825c82470e9c0914071882201c21cdc40906f107f622c81fc871f06dc02a84b083ef0d8c29d878683eb0fac0fb41d3871e077c07f884e828305040e941f183ea07c42ab427587ea0bc413a438d8a3606c427b4375880a11e2027c3c50ba614ba016c02d0042013a0c7c85b0001062608b830f03b5010e104804302fa060a021c18f0f160624395402b80560564021435f86fa0204407434d821e159219ac3ef08c611940f5849306670dd41cd431387da02fc18984b086630eac1de4149844a091a0a3c14702921b6a197c54f0f750cb61798346863b06bc1b283f508760a9c24f40b5816a046c43c42d783e21bfa16ac56503de17e2167c32906990b3611c840906d20f92157c33b067a096a156c64f09fd0aae1e483c705560b34167848d090d0a4615285fc818b0c94062427d84fa130212ec1ed04b90246048838d05ad09461ff83270695003e1c683a0800f001c007423787fa0de211ac02310d5072600680968027004c11b406381ce220a009c0130cb61a240c08676809f01340084013865a09bc1368261066a004c31886970c3e199433a802d003e08d435282d5009e095441982c30c9a070c3568023010a0c240088063021a03840e4404f805a11b423d825103161a8434382910c3e0cb40c686430042013c11887268027004c3108627003e08d4317828185a2097c00682b4846b0cc419982ae80270cc419980130cbe007c11a82af0d2908d600f8235031a18fa11ac331065e08d412a846d08e211ec22a82510d1e0a0434d83af063908d616182c90d3608d432440138cd60b4400986630cd60b4401684bb031a1902009c02d06620ccc15c837d055a120c2388255002600fa19ac33106661a7433386350d5e19ac00f82d10d4e0abe15c837d04aa13141564251866a))) (q (q (ReplayFast.packedGroup 6 0x4741748342833707440a0866c82e3050c02241578fe203443c14007800e220a061c0c302e2055a0ccc00b067a1ca40c68812832f173c3078613063a149a06fc83301be11c20acc159008901be08f806e832b06fc1528074830f0274171855e82b7016c1b281af02b501d608c803905ee0fcc0f9856900e9061602e84a704b210420c0c1fd092905fe005867e82fb0b24068416d808a05b20bdc5430ff105c61d9839f102d055e40983b11029042e085856e82a703e40374135826a131a0a5c32b02a503360a581570199039600580e480a3002c028407185c601c20b4c3ed02d1056e152829c8217168c18785a681bf12041c340a3826a028a05cc0df01ae081a004c009017101a61c5809b00d1041e20284be81db16b42d383190add036619480ec800b03640024087820e06d4184808681c30a9c30740d981c203640864107820e042c0da405182420a3201ec009047900361aa815b007a05ec0b6800d03c500f6028840906f200f40b8417b849a01420bcc21908c1030e3f687eb075e1fa2028c17b0af6030c0288284818705ec201835b0af620dc32580c3052e05e20bdc00b0a0105ce23884810d2105c63ee86db04de1f7a0b7c21d042615aa0abc15102ae1b2a095c1fb074204aa019c03302dd053e09788850085052e3c186e302aa1f7a061c14f0186024c0a5416f8146096a0b6c00b01e505ae37486c3031a1ad20b4c00b0afd058e005836106e1057e2bb84e3054e15d20a9c3fb077d01fe164807e8033007c00c414d8d0a0b5c16a41458fda1d3416487e480a301440ba401980321c0209fc3d3069904ee005833680e30a6c03841398016057a099c3ef072d04be0058172824b002c2a8410f8016090a084c2bd06bd040610b838e81eb0a8413a40f389f613ca072c77f0ff2036e0c6872081a7002c15740cd8dda054c3c940c381261dec362814d0ec502ae1fe83c081270cbc0a2815302a21b4a01dc0ab012600ea055c7fd0fe2098c402409384da099c3f7406b80161422030c00b0c761a0c0c68654809f002c29a404b80160bb4273804104ca1442024c6c304de1dfa021c00b00861df438f818d0fd5010600584de807705ec3fa401d803a1cfa010c33b03bd003605182fc8017012c005800d004200ec020804f009205f421a80450d6e02a417d8407109a04940b78239007a09ac0038168809f00841ae804980762254020c02100d60d540058021009e011435b843501520bec01d806b06d2078c09c800d021e1c1412f403b801605bc0108061019a0032005c0c3047200ec010800d0092101c1aa817d0016194c020809302e20e741c4803d025d002e010800d0076030c024835502fa002c026836f03ca04fc0e581d281270084006803b01860d540be82390ca601040494049818608e401d8021001a01ac0278369008a01243298093015605c2061c02100760d540f440af807213da01dc00d007a030c02486530076008402280af033e05c4080840b02f902be01d80af0019030e010803d03d20ac401dc00d0042012c022803d00c20124329804f02e201ac16d8659040200ec41f839b05fd00ee010804f001a08240f180f5007200ec1c684ed03ce13a2057c21f0cb101061188040809f013c0db81b30a71013e26981b10999012e0108045038d00861ac8020805b194c072800680430084126804b02de00f4057802d001a10d4061813502b6068441e810905960772025c021049a00b400680af0472012c069815a804302bc016802101b6008435b819704e20c043864021809e00f4057800d01e605640108221033903ce0ad800d009e087c01e80af005a065432c819e81b70564079404f81b600b4057804f01e7131c0e440db815e08e4016800d009e012c0ad404f826604d402740af805a16f4126802d0b7a08cc00680af107a012c0b3816e815f0d6409d802d0b7a003410286b7086a02bc11285bd001a087c11381b9030e036c2de800d0412089410f81b903560d8407981a903ae02f42b9413b805a066c09d800d040a058c0b5817103da072c0b6819882c716f4006821f113904ee0168205001a024c329804d030a05ac0578362805b00b40b1802d04220d6c09d800d0472012a0b1c409108d03d636281810ddd00b601e827301ea05bc0b1839b0059058e006883d037500b613980f502de10d41ad81a50e1a20f401682ff0732058a07ac0f5007a0e6a07ac27302de00340bf80cd01e905fe139835b04f60bfc35b800d086a056c05482fb03960ab40bf427b84e61adc1ad803d0e1a0e6c147827b05e2136c0d4854a851f0bdc01c82f30a5509ee26b81a90a8d09ce00681a704230d6c01e837908120c040e341e587a205c20ebc5d10baa07d42b9410f82fe1ada055c38904d5024e0498181021e02aa0b8c18502d602a40b841c78d9206041f081c70de609b437a41c784e209cc413417f832e09940bf819704ca13bc0c08734834f014c41e804b0ca601e2025c021009620f40e341a5834e0bc40d241bb843e058a0b5c1bb0fa205ac3cb41bb8302075a020c02100960102016c0f5005a069a0d2c211036e06920d5c1ab0a2606a42db41ab837606ac27e41998332079206dc0db037606ac28542058a9206ec0d584ce83cb143c0d485b28373003410481b901e606a42e885d50ae60cb42db41b9801a08240dd81ab09c2142c27e832d0a09) (ReplayFast.packedGroup 6 0x13d429e81190b360fa41c082ef0076007a02fc20900b213d402f8225043e15b403c858b049a02f42d2877303e9017e005820900b213d429e859b0b1e118411480450b4a119c219805d0ada041c009838100761baa02ec31b00aa017a02cc4f50b5603c402c805d0b1e16ac078856d0b3601842d28773024901862d5806100ba163c078856d0a7a166c27a83230b420c4405f800f0b3e0b7404e82ab0201018602e85ab0a7a166c2c780f10ada053400982ef07e6023c005803b0169017620085aa80630c6401840598446002c03c804500761ad432c804e800b0014443401f83da01a200bc017003e1b0a028c1650f1900a61718028808f0fdc0c7403f8592037a011c0610011008602e85fc80270d7400985a7004221542b74021818e002c010801380460cfc00980ed0b5a15bc27b80470063014412780f700621262009c0230ade004c18b859c8027002c00985a9004615bc27b8055012212ba009c4f7004615bc02a800b022e0cfc429859900ba0a7c4398413014210b424e803f0b46042c0c480bf06820f3400980cb014a14fa01fc4f7004615bc02a800b10a6166443980a108ca0ff41d483250782082441682270b21008e02c85a9007e164400580f1004616b202cc03f0b2213dc07885ad043212442ce403f807e09242d4403f80b213dc01f83150b3900fe1b98209048d008e19f859d062a008c01f40218042169a02cc0f10b5900fe01f8855004100fe2ce85a7062a00fa011c023043216b2011c5a707f208ac27b81210046168c02381db08d6127425180a110a6166402e84a701e215bc05f80f5014e14fa023c2a309ed008e27b8325075202ac05c820905161662010c56f0b3a13dc010830d06360c4442c83450b5a168c07e859106460c2c1a78289041209e42cc8053053601ca010c59d0ade14fc2048023017a02fc2c685a3064221641a5834501fe0b6c2c880470b5a01640f181c50041011e1118322804716742b7853f0812011c2d18321068a164401180cf0b59011e2ce856f0a7e023c27b8113008e16b41b583270b22132c141805304f2032c215848b048a0f1c08040478b3a15bc29f808f09ee01f42c8835105b6015410e80af008d0246057853e80fb02fc011859c80f70a94000403f89f2153201dc1830a79008e24a821b10ea044200dc51f0001000e04580908003202c01180f302e200ec3a887830036008c40287df015a0e54084880303a20704160867d0a4204ac20f843d08861104001807d00f6111c210848108a600041c3838303f2060408a849506a60dec0ea846308ce066c22780fb0f8604c40c8812c8077008c07982350075008e01f8281004613aa01fc80310161fc415c8023019a055a011c02302fa1d42011c023007e01143c18005100e050c3f880d10586202a0bec1710f061fc40be880a82a305440aa86dc83530be41ba4073823e017403984c8833b0fe403b418f87e60fb430e41878ab217b430282e10bfd061600586da82d707c42a081f30b2500a604e811900720a6c0c2402787e60bdc05a4005804e00a400241658016205c0bb87cc82c703440724153831e03ba0a5c00b02d501260248782828f0134445413384fe0592087c73f0eae062c0a9401380260c1207dc01301f503d6009822c803b03d400e877e81eb007c00d874e81e30cac101406180c2221a05bc0d5008501b6143840d02e9003e17c800e8027002c00940338016151401980b700da16e40f783590af901b62008033080e173c03684b90ae2173c2e5803301e204a42e440f1842a140a036c2490ae201b42e483eb0a8a140c02a8076816f140c07885c9054600cc07885c90a06151401c82f3016e10ec2e5835b008a1b6a05bc0390232126c24e8425014202dc07c817e81e306bc2818545023200cc11d80f5047e118c2338425083211740788039030e171417c810f094e170c01982f906ea09441a785710122173c2e382a909a1043e28182a50536170c128814681e3140c078854481eb08240198219042e082c2e785710b6a0eac0a540f182461722019c5cd0a06151401980f10b9606540d740f1806617342a2850301ea170c02e829b01e2002c0bf8415084a0f2444785b081e3173428180f50b860a6c2a285b90113002c03a40338b9a151417b85030072046407a85c30536172418083f1068e022424d85b1091203c401985c481eb17340d481ab021e172c2e685c90a060fc444c849d0926126c0f5847702420a8c2a28301007203d413b8257026609742e282d90b6104ce28182a307e20b7c099837d0016058c0ce8076821f0d9c0d585c90562140c2e683f11132128c23485b906ce08dc08785ce835706ac2e583670361051e2e785b90b96140c42a834f001615c42e38055028d06c61cd85ca835706ac0d7c24d0b7106ae28185cd032a15120d4c2f70a8902e61b3827c80c3018405c408780c2021a002c061000900be030802e834b0184125410d80c204320d0c6090c2617c40a3857682ff0464425415380161d32058c039084e10640a9855e812f0a6c14840478226011c2178431084a02840a980b081030df415e808104a501e602a856c80d709bc0354061812e01e40298060812f002c312817f04de098431182350cf500260118009012d067e00586dc833b0e1443080ee816708740594179801605e208ec315023900ce01982d8823b)) (q (ReplayFast.packedGroup 6 0x4ec028816106fa0ad401340138036002c0788007007a0014014801d008204ec028816106fa009c02582b70026222a014c01b001603c4003803d000a0074020813b00a205841be8027056e0b4400981f7111609c4027402780161e140bb87c4803f088c036401b8036014c192832700160004186800501e2007c03c800d06da009c1048227044600ec15980330961009e00580f1025e051c001401f803603c4003803d064a002c15b84a480370c9c0ba804300160004111813300ed003e00d80f10002003c15182a500b1006e078800b020e006c299807b0059006e00d8107060e002c078801f00d614740ad825d054a17042ee806102d6028c09a8187005217d200fc0f10016006c00f8003065200d40138527011a0b1200fc01f032a006a00fc01f01e2041c023800b0036046c0f9819308be115c231842508ce049c03882f705c20f241dc805d0abe019c02b808d06520d3c0298099072203640758069041200bc06081de803f03c408380470036002c015801f00ea01c200fc02b023607cc0c982f70669006e00580f100de01ec26e40178016000e00180f2801f01c4150852c8007005c00a800100060b1400682a509a9000e275800f002a01240008349000609bc01c874f0ff6148421e8441086e120404087f305a2021a001c1850dd61aec36f82c901a201fc0a180930db20c8400f800310fd005e00a8001002e00540c286eb0d7613ac36f82c90d86001403f80d10db2062c0278143012605442118292802f09bc00b874e801f000400d80f3006200540a08132801b00340074047801a011a03ec00d032d01e6006815e80ef003428f4073801a1362038c00d0a6101be006856680d700342fd4069801a1862033c00d0c2d0166006861a80af00342f2402f801a17aa016c00d0c3900ae0068058803f00341ae401b801a006a00bc0a90fb9005600a800b002d005600580150091005e012800700ae037406a8017005a073200bc083076a069401784ea802b04fc0028015002e05dc3df82890cae062c3f24017800a005400f80da802b005400b801f81ce001a00bc005002e0ae40c687250d6a099442e8722802f0014068814b02aa1c0a00ac017000a005400f8255050e11c40c681750086120420682010055005600a801f8586019c3734015801a00140078015003e062c09d86570fd1007e2eb83af08e211540e180070606031c18f4015802e001400a816102ee0df43e2818b0cae1f9a00ac005101a1b9c1b080150fc1001640b80690dd2007c02281430f1600143fc80d10586204a034c7f900cf09bc000401f8fc6007c37487f902f61e2c0aa80d0803f007c23a84450eae1e2c0b88520803f1fe43ab8833102d00361ab804506aa002c2808357001a0cec04a82cd003d01861f782f700c212b425e833280c3106c214817f01f2157a02fc0d7016d017608c80b080b7002c087402783e6009a015c71b00561ca202cc0590a620a6c3014059854a0a64291403b8a2a0a9c2f740398fba1dfc0aa86de806702fc2f3403180d6013a015c3af0c8d00862aa81cc80270ea4062400f801e01742f8400f801e004c01d855c801f003c2f4805d0be2157402f803100b215dc2928055001600e401586130452119c20c802080570eac111802a801f01642bb805d0be2085c115855d00be00c429280550016044c05e800f0c0e027401c807105c617f41bb81d9026a00cc02d80fb02710176018812900bd00c601885f10c1601642bb852500aa002c0ce855c8063018430580590aee149402e803080bf01642bb852500aa002c308805f07d2157403380770c15019e2ae805f0a4a093401c85250be208a42338419075a01642bb80550016008202fc6130016100402f85f080c3100430940598aba03c430981490be20fb4292811f00b201843058313094611a40b44061829217c401d80130a4a00e4078861300b20184303806707ba08a401484670bfa106409a822f0065019e17181490be21494078861307da177c0db82e480c306a40a485f100b21494044861080b3149402c80690a4a041c03381ad00c1019e07886130a4a025c1a78609074601a42f8855d020e18440f982cf026e12fc1ec80390076004c093811f00ce0a541698269021a17a405d820f0482038c22f809b08ae177c0ff815d034501a6292824d00b1017e308805f0ab9018630885250546182c2ae824d0be2017e0f98525023e184420e8463084a157409b803907920b842af85df0c0e02641c886db02b2078202ec2a30a4900ee29281ef037a00ec030857700ba017a030c143020e0d7202fc1ef0a4a06f408f805f0142119424a823f0326184c104820d07ce0cc42f4405f8a4a017c01b81ef037a031c11d806f01f20084193825105b60f0c104837680bf07bc0de803a80bb015429240218be20684037834f00410166151860a8077048c305401f827a13aa009c0590a7a166c00f805d00260e0401d85a502f20e942c781050b1500ee005805f00b20eb401d405d8016017c02c83ad00ba169401dc8570075017600f80590a7a166c27a811d02f212642c7842d0ac604142b6816f00b9007e02f80590a7a166c27a801f0026018435f88570ac616942b6811d043a214402e4061803e004c005805f00b20eb4030803b8ce6011401d86dc80c3017c02c853d0b36158c42b856d0166169200fc58700b2) (ReplayFast.packedGroup 4 0x9000604bc026800b0002053c03180c30016003a000c001002e000c0058005000e016c252801d003600341b0852700321df43bf878502e60952000c0010012000c097804d029e0094042802100be0374008809f02ce01940864001802e000c0058005000e016c009801b001a0d8429381cf01160c0c0008019002a1dfa00cc003001600140c587e501a2050c01b8045033d005e001800b000a1fb40c5878c802b1df400a87888003149c006832101c2000200ac0c9058d004e001805b001600140a2818b10c9000e0058003034e00260098017008a0024014800b000a12ac003801b001a0d8430a81ed03e617842f98103049a01f2009c13f002e010c011802a801304fc02180090396002c00280d3072603940158013007d002609f804300160014013801f03a20dfc072801902c2066407480090029007e005801e8057034c16480e480530b6c013c0430016001400380e50e1a12ac0138701005200ac06980ad02a6015426e836100e500ae00580270e020394386802901de11c424084ab027e0e5439c81cb0ef100a601480e4804f1c34072802700530afc09f402782da050c0b1401f8ef2063438d401b8ac2004e1b0800c800f006c003801f0085001e003801b0786088c32c4007803603c4003803d0026002c002801d0082))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12449 : (runProg 6 (evenMask 217) (s12449,get4 s12449 0) p12449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h22 h36 h72 h76 h86 h88 h90 h92 h100 h102 h104 h106 h114 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2571 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s12449 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7537 u88 88) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1478,(R u127 Z3294 127),Z5832⟩,⟨(R u1 Z415 1),(R u102 Z1959 102),Z3697,(R (R Z6375 u88 88) u104 104)⟩,⟨(R u79 Z744 79),(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z4805 u72 72),(R (R Z6903 u82 82) u88 88)⟩,⟨(R u22 Z1089 22),Z2977,Z5219,(R (R Z7206 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7716 u104 104) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1529,Z3418,(R Z5963 u82 82)⟩,⟨(R u79 Z556 79),(R u36 Z2047 36),Z3763,Z6611⟩,⟨(R u15 Z767 15),(R u102 Z2376 102),(R Z4880 u72 72),(R (R Z6949 u88 88) u98 98)⟩,⟨(R Z1180 u88 88),(R (R Z3120 u92 92) u122 122),Z5304,(R Z7244 u82 82)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1629,Z3493,Z6079⟩,⟨(R u15 Z634 15),Z2152,Z3868,(R Z6749 u82 82)⟩,⟨(R (R Z969 u81 81) u115 115),Z2476,(R Z4936 u76 76),(R (R Z7041 u82 82) u92 92)⟩,⟨Z1235,(R Z3227 u118 118),Z5463,(R Z7402 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),(R u36 Z1819 36),Z3615,(R Z6210 u82 82)⟩,⟨Z710,(R u36 Z2250 36),(R Z4753 u72 72),(R Z6797 u88 88)⟩,⟨Z1049,(R u22 Z2768 22),(R (R Z5041 u76 76) u106 106),(R (R Z7174 u82 82) u88 88)⟩,⟨(R Z1392 u92 92),(R u127 Z3260 127),(R Z5637 u106 106),(R (R Z7508 u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1500,(R u127 Z3298 127),(R Z5844 u106 106)⟩,⟨(R u65 Z450 65),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),Z3719,(R (R Z6563 u98 98) u118 118)⟩,⟨(R u79 Z751 79),Z2328,(R Z4811 u72 72),(R Z6908 u82 82)⟩,⟨(R u22 Z1093 22),(R u63 Z3024 63),Z5245,(R (R Z7211 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7761 u98 98) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u90 Z1545 90),Z3439,Z5996⟩,⟨Z579,Z2083,Z3830,(R Z6670 u122 122)⟩,⟨(R u79 Z794 79),(R u102 Z2389 102),(R Z4898 u72 72),(R Z6955 u88 88)⟩,⟨(R u22 Z1185 22),(R u127 Z3153 127),Z5310,(R (R Z7252 u82 82) u98 98)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1654 u88 88) u92 92),Z3542,Z6135⟩,⟨Z690,Z2156,Z3879,(R (R Z6754 u82 82) u98 98)⟩,⟨Z973,Z2493,(R Z4963 u76 76),(R Z7072 u98 98)⟩,⟨(R (R Z1287 u81 81) u121 121),(R u63 Z3233 63),(R Z5490 u106 106),(R Z7407 u88 88)⟩⟩,⟨⟨Z365,(R u36 Z1825 36),Z3619,(R (R Z6230 u82 82) u122 122)⟩,⟨Z716,Z2255,(R Z4771 u72 72),(R (R Z6804 u88 88) u118 118)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R u127 Z2841 127),Z5058,(R (R Z7186 u82 82) u118 118)⟩,⟨Z1402,(R u63 Z3265 63),(R Z5690 u106 106),(R Z7518 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7559 u88 88) u118 118),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u22 Z1508 22),Z3392,(R Z5850 u106 106)⟩,⟨(R Z482 u26 26),Z2016,Z3745,(R Z6574 u104 104)⟩,⟨(R u15 Z759 15),Z2355,(R Z4836 u72 72),(R (R Z6915 u82 82) u118 118)⟩,⟨Z1141,(R u127 Z3063 127),Z5266,(R (R Z7227 u82 82) u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 (R u15 Z1573 15) 63),Z3455,Z6011⟩,⟨Z587,Z2107,Z3848,(R Z6687 u122 122)⟩,⟨(R (R Z888 u26 26) u50 50),(R u63 (R u15 Z2417 15) 63),(R Z4902 u72 72),(R Z6990 u118 118)⟩,⟨(R u22 Z1193 22),Z3195,(R Z5436 u106 106),(R (R (R Z7276 u82 82) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R u49 (R u1 Z1678 1) 49),Z3578,(R Z6167 u122 122)⟩,⟨Z696,Z2217,(R (R Z4738 u72 72) u76 76),(R Z6765 u88 88)⟩,⟨Z981,(R Z2505 u104 104),(R Z4989 u76 76),(R (R Z7088 u88 88) u104 104)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R u63 Z3238 63),Z5503,(R (R Z7432 u92 92) u118 118)⟩⟩,⟨⟨Z375,(R u36 Z1833 36),Z3637,(R Z6310 u98 98)⟩,⟨(R u15 Z726 15),(R u36 Z2259 36),(R Z4778 u72 72),(R Z6837 u118 118)⟩,⟨(R u22 Z1080 22),(R Z2882 u52 52),(R Z5095 u106 106),(R (R Z7192 u82 82) u98 98)⟩,⟨Z1412,(R u63 Z3270 63),(R Z5735 u106 106),(R (R (R Z7524 u88 88) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1515 22),Z3397,Z5867⟩,⟨Z512,(R u36 Z2036 36),Z3759,Z6584⟩,⟨(R u15 Z763 15),Z2364,(R Z4856 u72 72),(R Z6944 u118 118)⟩,⟨Z1171,Z3094,Z5290,(R (R Z7238 u82 82) u98 98)⟩⟩,⟨⟨(R u36 Z159 36),(R u127 (R u79 Z1599 79) 127),Z3465,Z6038⟩,⟨Z591,Z2144,Z3861,(R Z6731 u82 82)⟩,⟨Z960,(R u127 (R u79 Z2443 79) 127),(R Z4926 u76 76),(R Z7029 u118 118)⟩,⟨(R u22 Z1197 22),Z3201,(R Z5457 u106 106),(R (R (R Z7292 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u36 Z1770 36),Z3591,(R (R Z6194 u82 82) u98 98)⟩,⟨Z704,Z2240,(R (R Z4748 u72 72) u76 76),(R Z6793 u88 88)⟩,⟨(R u116 Z1006 116),(R u116 (R u114 Z2688 114) 116),(R Z5035 u76 76),(R (R Z7094 u88 88) u122 122)⟩,⟨Z1366,(R u127 Z3250 127),Z5605,(R (R Z7472 u104 104) u118 118)⟩⟩,⟨⟨Z406,Z1871,Z3656,(R (R Z6364 u88 88) u98 98)⟩,⟨(R u15 Z735 15),Z2274,(R Z4783 u72 72),(R Z6884 u82 82)⟩,⟨(R u22 Z1085 22),(R (R (R Z2909 u88 88) u104 104) u118 118),Z5211,(R (R Z7202 u82 82) u88 88)⟩,⟨(R Z1418 u26 26),(R u63 Z3274 63),Z5750,(R (R (R Z7529 u88 88) u98 98) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7546 u88 88) u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1482,(R u127 Z3295 127),Z5836⟩,⟨(R u65 Z440 65),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),Z3703,(R (R Z6394 u88 88) u118 118)⟩,⟨(R u79 Z745 79),Z2295,(R (R Z4806 u72 72) u106 106),(R (R Z6905 u82 82) u92 92)⟩,⟨(R u22 Z1090 22),(R (R Z2989 u26 26) u50 50),Z5221,(R (R (R Z7208 u82 82) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7721 u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1533 90),Z3420,(R Z5974 u88 88)⟩,⟨(R u79 Z557 79),(R u36 Z2048 36),Z3764,(R Z6636 u104 104)⟩,⟨(R u15 Z768 15),Z2377,(R Z4882 u72 72),(R Z6950 u88 88)⟩,⟨Z1181,(R u63 Z3127 63),Z5305,(R (R Z7246 u82 82) u118 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1630,Z3495,Z6083⟩,⟨(R u79 Z647 79),Z2153,Z3873,(R (R Z6750 u82 82) u88 88)⟩,⟨Z970,Z2477,(R Z4955 u76 76),(R (R Z7046 u82 82) u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z3228 u118 118) u122 122),(R Z5481 u106 106),(R (R Z7404 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R u36 Z1820 36),Z3616,(R Z6211 u82 82)⟩,⟨Z711,(R u36 Z2251 36),(R (R Z4761 u72 72) u106 106),(R (R Z6799 u88 88) u104 104)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2806,(R Z5052 u76 76),(R (R Z7176 u82 82) u92 92)⟩,⟨Z1399,(R u127 Z3261 127),Z5650,(R (R (R Z7510 u88 88) u92 92) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u22 Z1502 22),(R u127 Z3299 127),(R Z5847 u106 106)⟩,⟨(R u65 Z452 65),Z1978,Z3733,(R (R Z6564 u98 98) u118 118)⟩,⟨(R u79 Z754 79),Z2345,(R Z4812 u72 72),(R (R Z6910 u82 82) u104 104)⟩,⟨(R u22 Z1094 22),(R u63 Z3025 63),Z5255,(R (R (R Z7213 u82 82) u88 88) u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7825 u104 104) u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3451,(R Z6002 u104 104)⟩,⟨Z580,Z2084,Z3831,(R Z6671 u122 122)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u102 Z2394 102),(R Z4899 u72 72),(R (R Z6957 u88 88) u118 118)⟩,⟨(R u22 Z1186 22),(R u127 Z3154 127),Z5311,(R (R (R Z7255 u82 82) u98 98) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1656 u88 88),Z3553,Z6146⟩,⟨Z693,Z2189,Z3881,(R (R Z6757 u82 82) u104 104)⟩,⟨Z975,(R Z2501 u104 104),(R Z4964 u76 76),(R Z7080 u118 118)⟩,⟨(R u90 Z1320 90),(R u63 Z3234 63),(R Z5491 u106 106),(R (R Z7409 u88 88) u118 118)⟩⟩,⟨⟨Z369,(R u36 Z1827 36),Z3620,Z6234⟩,⟨Z719,(R u36 Z2256 36),(R Z4772 u72 72),(R (R Z6805 u88 88) u122 122)⟩,⟨(R u22 Z1077 22),(R u127 Z2852 127),Z5061,(R (R Z7188 u82 82) u88 88)⟩,⟨Z1403,(R u63 Z3267 63),Z5706,(R (R Z7520 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7562 u88 88) u118 118),Z35,Z35⟩,(R u22 Z1509 22),Z3393,(R Z5851 u106 106)⟩,⟨(R Z483 u26 26),(R Z2027 u104 104),Z3746,(R Z6576 u104 104)⟩,⟨(R u15 Z760 15),Z2358,(R Z4846 u72 72),(R (R Z6916 u82 82) u122 122)⟩,⟨Z1153,Z3071,Z5267,(R (R (R Z7231 u82 82) u92 92) u104 104)⟩⟩,⟨⟨(R u65 Z130 65),(R u127 (R u79 Z1589 79) 127),Z3456,Z6012⟩,⟨Z588,(R (R Z2131 u97 97) u106 106),Z3854,(R Z6714 u82 82)⟩,⟨Z917,(R u63 (R u15 Z2420 15) 63),(R Z4903 u72 72),(R (R Z6999 u98 98) u118 118)⟩,⟨(R u22 Z1194 22),Z3196,Z5440,(R (R (R Z7277 u82 82) u104 104) u122 122)⟩⟩,⟨⟨Z247,(R u49 (R u1 Z1679 1) 49),Z3582,(R Z6170 u82 82)⟩,⟨Z697,Z2224,(R (R Z4740 u72 72) u76 76),(R Z6767 u92 92)⟩,⟨Z982,(R u49 Z2518 49),(R Z5009 u76 76),(R Z7089 u88 88)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R u63 Z3241 63),Z5506,(R Z7442 u118 118)⟩⟩,⟨⟨Z377,(R u36 Z1836 36),Z3639,(R (R Z6354 u88 88) u92 92)⟩,⟨(R u15 Z727 15),(R u36 Z2260 36),(R Z4780 u72 72),(R (R Z6846 u98 98) u118 118)⟩,⟨(R u22 Z1081 22),Z2883,Z5099,(R (R Z7195 u82 82) u104 104)⟩,⟨Z1413,(R u63 Z3271 63),(R Z5737 u106 106),(R (R Z7525 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7680 u92 92) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1516,Z3399,Z5870⟩,⟨(R u15 Z518 15),(R u36 Z2037 36),Z3760,Z6587⟩,⟨(R u15 Z764 15),Z2367,(R Z4857 u72 72),(R Z6946 u88 88)⟩,⟨(R Z1176 u88 88),(R Z3096 u52 52),(R Z5295 u106 106),(R Z7239 u82 82)⟩⟩,⟨⟨(R u36 Z161 36),Z1606,Z3467,(R Z6046 u88 88)⟩,⟨Z618,Z2145,Z3863,(R Z6734 u88 88)⟩,⟨(R (R Z965 u81 81) u115 115),(R u127 (R u79 Z2446 79) 127),(R Z4933 u76 76),(R (R Z7036 u118 118) u122 122)⟩,⟨(R u22 Z1198 22),(R (R Z3224 u118 118) u122 122),Z5460,(R (R Z7308 u88 88) u92 92)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1812 u97 97) u100 100) u115 115),Z3595,(R (R Z6195 u82 82) u98 98)⟩,⟨Z705,Z2242,(R (R Z4749 u72 72) u76 76),(R (R Z6794 u88 88) u92 92)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R u116 Z2691 116),(R (R Z5038 u76 76) u106 106),(R (R Z7116 u92 92) u118 118)⟩,⟨Z1367,(R u127 Z3253 127),Z5606,(R Z7481 u118 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1892 u38 38),Z3661,(R Z6366 u88 88)⟩,⟨(R u15 Z741 15),(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z4800 u72 72),(R Z6887 u88 88)⟩,⟨(R u22 Z1086 22),(R u49 Z2914 49),Z5214,(R (R (R Z7203 u82 82) u88 88) u92 92)⟩,⟨(R Z1420 u26 26),(R u127 Z3291 127),Z5751,(R (R (R Z7530 u88 88) u98 98) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7547 u88 88) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1494,(R u127 Z3296 127),Z5837⟩,⟨(R u65 Z441 65),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),Z3716,(R Z6470 u92 92)⟩,⟨(R u79 Z747 79),Z2318,(R Z4809 u72 72),(R Z6906 u82 82)⟩,⟨(R u22 Z1091 22),(R (R Z2990 u26 26) u50 50),Z5236,(R (R Z7209 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7725 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z1538 90),Z3434,Z5994⟩,⟨Z569,(R u36 Z2049 36),Z3823,Z6655⟩,⟨(R u79 Z787 79),(R u102 Z2382 102),(R (R Z4886 u72 72) u106 106),(R Z6953 u88 88)⟩,⟨(R u22 Z1183 22),(R u63 Z3128 63),Z5307,(R (R Z7247 u82 82) u122 122)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z1631,Z3496,(R Z6102 u82 82)⟩,⟨(R u79 Z659 79),Z2154,Z3874,(R (R Z6752 u82 82) u92 92)⟩,⟨Z971,Z2478,(R (R Z4959 u76 76) u106 106),(R Z7048 u82 82)⟩,⟨(R u90 Z1262 90),(R (R Z3229 u118 118) u122 122),(R Z5488 u106 106),(R Z7405 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),(R u36 Z1822 36),Z3617,(R Z6215 u82 82)⟩,⟨Z714,Z2252,(R Z4765 u72 72),(R Z6801 u88 88)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R u63 Z2815 63),(R Z5054 u76 76),(R Z7177 u82 82)⟩,⟨Z1400,(R u127 Z3263 127),Z5651,(R (R Z7512 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7553 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1503,(R u127 Z3300 127),(R Z5848 u106 106)⟩,⟨Z459,Z2001,Z3735,(R (R Z6567 u98 98) u122 122)⟩,⟨(R u79 Z757 79),Z2348,(R Z4827 u72 72),(R Z6912 u82 82)⟩,⟨(R u22 Z1095 22),(R u127 Z3050 127),Z5256,(R (R (R Z7214 u82 82) u88 88) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u63 (R u15 Z1569 15) 63),Z3452,(R Z6004 u104 104)⟩,⟨Z581,Z2104,Z3832,Z6675⟩,⟨(R u49 (R u1 Z830 1) 49),Z2401,(R Z4900 u72 72),(R (R Z6958 u88 88) u122 122)⟩,⟨Z1190,Z3177,Z5312,(R (R Z7263 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1657 u88 88) u92 92),Z3572,Z6151⟩,⟨Z694,Z2212,(R (R Z4734 u72 72) u76 76),(R Z6759 u82 82)⟩,⟨Z976,(R Z2502 u104 104),(R Z4980 u76 76),(R Z7084 u88 88)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R u63 Z3236 63),(R Z5492 u106 106),(R (R Z7410 u88 88) u122 122)⟩⟩,⟨⟨Z372,(R u36 Z1829 36),Z3632,(R Z6238 u88 88)⟩,⟨Z722,(R u36 Z2257 36),(R Z4773 u72 72),(R (R Z6822 u92 92) u104 104)⟩,⟨(R u22 Z1078 22),Z2873,Z5070,(R (R Z7190 u82 82) u92 92)⟩,⟨Z1404,(R u63 Z3268 63),Z5731,(R (R Z7521 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7563 u88 88) u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1510,Z3394,(R Z5852 u106 106)⟩,⟨(R Z485 u26 26),(R Z2028 u104 104),Z3756,Z6579⟩,⟨(R u15 Z761 15),Z2360,(R (R Z4852 u72 72) u106 106),(R Z6930 u118 118)⟩,⟨Z1167,Z3087,Z5288,(R (R Z7233 u82 82) u92 92)⟩⟩,⟨⟨Z141,(R u127 (R u79 Z1595 79) 127),Z3458,(R Z6023 u118 118)⟩,⟨Z589,(R (R (R Z2133 u97 97) u106 106) u121 121),Z3858,(R Z6717 u88 88)⟩,⟨Z948,(R u63 (R u15 Z2421 15) 63),(R Z4922 u76 76),(R Z7007 u118 118)⟩,⟨(R u22 Z1195 22),Z3197,(R Z5447 u106 106),(R (R Z7285 u82 82) u118 118)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z1737 u38 38) u50 50),Z3585,(R (R Z6178 u82 82) u88 88)⟩,⟨Z702,Z2230,(R (R (R Z4744 u72 72) u76 76) u106 106),(R Z6779 u88 88)⟩,⟨Z984,(R u116 (R u114 Z2684 114) 116),(R Z5010 u76 76),(R Z7091 u88 88)⟩,⟨Z1341,(R u127 Z3248 127),Z5507,(R (R Z7451 u98 98) u118 118)⟩⟩,⟨⟨Z378,(R (R u36 Z1843 36) u52 52),Z3641,(R (R Z6362 u88 88) u98 98)⟩,⟨(R u15 Z731 15),Z2261,(R Z4781 u72 72),(R (R Z6867 u104 104) u118 118)⟩,⟨(R u22 Z1082 22),(R Z2884 u52 52),(R Z5174 u106 106),(R Z7197 u82 82)⟩,⟨Z1414,(R u63 Z3272 63),Z5742,(R (R Z7526 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7695 u98 98) u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1520 22),Z3412,Z5872⟩,⟨(R u15 Z519 15),Z2038,Z3761,(R Z6595 u118 118)⟩,⟨(R u15 Z765 15),(R Z2369 u38 38),(R Z4858 u72 72),(R (R Z6947 u88 88) u92 92)⟩,⟨(R Z1177 u88 88),(R u116 Z3105 116),(R Z5296 u106 106),(R Z7240 u82 82)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z1617,Z3488,(R Z6062 u98 98)⟩,⟨(R u15 Z621 15),Z2146,Z3864,(R Z6746 u118 118)⟩,⟨(R (R Z966 u81 81) u115 115),(R u127 (R u79 Z2447 79) 127),(R Z4934 u76 76),(R Z7038 u82 82)⟩,⟨Z1199,(R (R Z3225 u118 118) u122 122),Z5461,(R Z7400 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1814 u97 97) u100 100) u115 115),Z3613,(R (R Z6196 u82 82) u98 98)⟩,⟨Z708,Z2246,(R (R Z4750 u72 72) u76 76),(R Z6795 u88 88)⟩,⟨Z1023,(R u116 (R (R Z2698 u100 100) u115 115) 116),(R (R Z5039 u76 76) u106 106),(R Z7126 u118 118)⟩,⟨(R Z1388 u92 92),(R u127 Z3254 127),Z5607,(R (R (R Z7502 u88 88) u92 92) u98 98)⟩⟩,⟨⟨(R u1 Z411 1),(R u102 Z1899 102),Z3680,(R (R Z6373 u88 88) u104 104)⟩,⟨(R u79 Z742 79),(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z4801 u72 72),(R Z6899 u118 118)⟩,⟨(R u22 Z1087 22),(R u49 Z2920 49),(R Z5215 u106 106),(R (R Z7204 u82 82) u88 88)⟩,⟨Z1470,(R u127 Z3292 127),(R Z5820 u106 106),(R (R Z7532 u88 88) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7548 u88 88) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1496,(R u127 Z3297 127),(R Z5840 u106 106)⟩,⟨(R u65 Z447 65),(R (R u102 (R Z1975 u98 98) 102) u118 118),Z3718,Z6515⟩,⟨(R u79 Z748 79),Z2319,(R Z4810 u72 72),(R (R Z6907 u82 82) u98 98)⟩,⟨(R u22 Z1092 22),(R (R Z2991 u26 26) u50 50),Z5244,(R (R Z7210 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u90 Z1539 90),Z3437,Z5995⟩,⟨Z573,Z2050,Z3829,(R Z6667 u118 118)⟩,⟨(R u79 Z788 79),(R u102 Z2388 102),(R (R Z4888 u72 72) u106 106),(R Z6954 u88 88)⟩,⟨(R u22 Z1184 22),(R u63 Z3140 63),Z5308,(R (R (R Z7250 u82 82) u98 98) u104 104)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z1653 u88 88) u92 92),Z3517,(R Z6122 u92 92)⟩,⟨Z671,Z2155,Z3875,(R Z6753 u82 82)⟩,⟨Z972,Z2479,(R Z4962 u76 76),(R (R Z7051 u82 82) u118 118)⟩,⟨(R u90 Z1267 90),(R u63 Z3232 63),(R Z5489 u106 106),(R Z7406 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1823 36),Z3618,(R (R Z6227 u82 82) u118 118)⟩,⟨Z715,(R u36 Z2253 36),(R Z4769 u72 72),(R Z6802 u88 88)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R u127 Z2840 127),(R Z5055 u76 76),(R (R Z7181 u82 82) u104 104)⟩,⟨Z1401,Z3264,(R Z5688 u106 106),(R Z7516 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7556 u88 88) u122 122),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1504,Z3324,(R Z5849 u106 106)⟩,⟨Z472,Z2002,Z3739,Z6571⟩,⟨Z758,Z2352,(R Z4835 u72 72),(R Z6913 u82 82)⟩,⟨(R u22 Z1096 22),(R u127 Z3051 127),Z5265,(R (R Z7220 u82 82) u104 104)⟩⟩,⟨⟨(R u65 Z127 65),(R u63 (R u15 Z1572 15) 63),Z3454,Z6007⟩,⟨Z585,Z2105,Z3847,(R Z6683 u118 118)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 (R u15 Z2411 15) 63),(R Z4901 u72 72),(R (R Z6980 u92 92) u118 118)⟩,⟨Z1192,Z3194,Z5432,(R (R Z7273 u82 82) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R u49 (R u1 Z1669 1) 49),Z3575,(R Z6166 u122 122)⟩,⟨Z695,Z2214,(R (R Z4736 u72 72) u76 76),(R (R Z6762 u82 82) u118 118)⟩,⟨Z978,(R Z2504 u104 104),(R Z4988 u76 76),(R (R Z7085 u88 88) u98 98)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R u63 Z3237 63),(R Z5493 u106 106),(R (R Z7427 u92 92) u104 104)⟩⟩,⟨⟨Z374,(R u36 Z1831 36),Z3635,(R Z6286 u118 118)⟩,⟨Z723,Z2258,(R Z4776 u72 72),(R (R Z6827 u92 92) u118 118)⟩,⟨(R u22 Z1079 22),Z2875,Z5071,(R Z7191 u82 82)⟩,⟨Z1411,(R u63 Z3269 63),(R Z5734 u106 106),(R (R Z7522 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1514 22),Z3395,Z5861⟩,⟨(R (R Z507 u76 76) u106 106),(R u36 Z2035 36),Z3758,Z6583⟩,⟨(R u15 Z762 15),Z2361,(R Z4855 u72 72),(R Z6932 u88 88)⟩,⟨Z1168,(R Z3092 u52 52),Z5289,(R (R (R Z7236 u82 82) u92 92) u118 118)⟩⟩,⟨⟨Z158,(R u127 (R u79 Z1598 79) 127),Z3464,(R Z6027 u122 122)⟩,⟨Z590,(R (R (R Z2134 u97 97) u106 106) u121 121),Z3860,(R Z6729 u118 118)⟩,⟨Z949,(R u127 (R u79 Z2437 79) 127),(R Z4924 u76 76),(R (R Z7020 u104 104) u118 118)⟩,⟨(R u22 Z1196 22),Z3200,Z5451,(R (R Z7288 u82 82) u118 118)⟩⟩,⟨⟨(R u102 Z282 102),Z1765,Z3589,(R (R Z6186 u82 82) u92 92)⟩,⟨Z703,Z2238,(R (R Z4747 u72 72) u76 76),(R Z6791 u118 118)⟩,⟨Z987,(R u116 (R u114 Z2686 114) 116),(R Z5011 u76 76),(R (R Z7093 u88 88) u118 118)⟩,⟨Z1343,(R u127 Z3249 127),(R Z5601 u106 106),(R Z7459 u118 118)⟩⟩,⟨⟨Z379,(R (R u36 Z1844 36) u52 52),Z3654,(R (R Z6363 u88 88) u98 98)⟩,⟨(R u15 Z732 15),(R u36 Z2262 36),(R Z4782 u72 72),(R Z6876 u118 118)⟩,⟨(R u22 Z1083 22),(R Z2885 u52 52),(R Z5175 u106 106),(R (R Z7200 u82 82) u118 118)⟩,⟨(R Z1416 u26 26),(R u63 Z3273 63),Z5747,(R (R Z7527 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7703 u118 118),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1527 90),Z3417,Z5935⟩,⟨(R u79 Z551 79),Z2039,Z3762,(R Z6599 u122 122)⟩,⟨(R u15 Z766 15),(R Z2373 u38 38),(R Z4879 u72 72),(R Z6948 u88 88)⟩,⟨(R Z1179 u88 88),(R u116 Z3114 116),Z5300,(R (R Z7241 u82 82) u104 104)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z1627,Z3489,Z6067⟩,⟨(R u15 Z622 15),Z2150,Z3866,(R Z6748 u82 82)⟩,⟨(R (R Z967 u81 81) u115 115),Z2454,(R Z4935 u76 76),(R (R Z7039 u82 82) u88 88)⟩,⟨Z1202,(R Z3226 u122 122),Z5462,(R (R Z7401 u88 88) u98 98)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z1815 u97 97) u100 100) u115 115),Z3614,(R Z6199 u82 82)⟩,⟨Z709,Z2248,(R Z4751 u72 72),(R (R Z6796 u88 88) u98 98)⟩,⟨(R u22 Z1025 22),(R u49 Z2706 49),(R (R Z5040 u76 76) u106 106),(R Z7165 u118 118)⟩,⟨(R Z1390 u92 92),(R u127 Z3257 127),(R Z5635 u106 106),(R (R (R Z7505 u88 88) u92 92) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),(R u102 Z1906 102),Z3684,(R (R Z6374 u88 88) u104 104)⟩,⟨(R u79 Z743 79),(R (R Z2293 u76 76) u100 100),(R Z4802 u72 72),(R Z6902 u82 82)⟩,⟨(R u22 Z1088 22),(R u49 Z2921 49),Z5218,(R (R (R Z7205 u82 82) u88 88) u98 98)⟩,⟨Z1471,(R u127 Z3293 127),Z5827,(R Z7534 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12449 ok12449)
