import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771570872336) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1135020364117311566) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 8117450179329202356244) (lf 119311307530437) (lf 119311307530437)) (lf 70926889492573)) (node (node (lf 15944059559947) (lf 927841584031383576) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651826838) (lf 846758100181942292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 972891879862042662) (lf 68725987057755) (lf 68725987057755)) (lf 17249042624)) (node (node (lf 117108525670547) (lf 7822203208151649861676) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564847) (lf 1098986074036666436) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 129757136912476) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 778263) (lf 12214599734) (lf 778263) (lf 778263)) (node (lf 129757137731786) (lf 14495809548) (lf 129757137731786) (lf 129757137731786)) (lf 7852679251) (lf 3219847))) (node (node (node (lf 1409359877) (lf 9664593936) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 138546787516512) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 11945787428) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719069)) (node (node (lf 11745239183) (lf 138546787385368) (lf 11745239183) (lf 11745239183)) (node (lf 12886417576) (lf 107764957872164) (lf 12886417576) (lf 12886417576)) (node (lf 16980353243) (lf 114361155321906) (lf 16980353243) (lf 16980353243)) (lf 3522833)) (node (node (lf 12282159239) (lf 7896026213243641315372) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 118761216008272) (lf 680003) (lf 680003)) (node (lf 15436906664) (lf 972888582535069752) (lf 15436906664) (lf 15436906664)) (lf 3227987)) (node (node (lf 2214830105) (lf 12885884992) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125297862) (lf 1769484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306159701) (lf 927831143100301328))) (node (node (node (lf 10134560903) (lf 864776894657298456) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 936853734980976648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 118759604289572) (lf 119311441748119) (lf 119311441748119)) (lf 1056887)) (node (node (lf 114909770817673) (lf 10469965852) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738222026797) (lf 12348547128) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695248) (lf 129754989428796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195173)) (node (node (lf 14698127515) (lf 954857685445673004) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 74769206706184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 972892980850081852) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 417827) (lf 14630715482) (lf 417827) (lf 417827)) (node (lf 14027448465) (lf 990900775847247884) (lf 14027448465) (lf 14027448465)) (lf 8121147495) (lf 94568939520044))) (node (node (node (lf 92918464454789) (lf 94564442800152) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089971177395601554) (lf 97862910623756) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 1062963868517138468) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 14161191059) (lf 95668786282536) (lf 14161191059) (lf 14161191059)) (node (lf 106115557073053) (lf 118759201955890) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892515) (lf 14497169482) (lf 1892515) (lf 1892515)) (lf 3309875)) (node (node (lf 121506572230805) (lf 105564793733166) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698504331) (lf 120955406614536) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 1062968272603676742) (lf 7584210991) (lf 7584210991)) (lf 3457393)) (node (node (lf 100616656707719) (lf 963872581281824826) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 101165002326036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693423836756607032) (lf 102265520914490)))) (node (node (node (node (lf 1106053) (lf 756683909751963664) (lf 1106053) (lf 1106053)) (node (lf 96218878664843) (lf 116555749523540) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 972892978165727252) (lf 134705007206611) (lf 134705007206611)) (lf 68726792364093)) (node (node (lf 9887580933094851559428) (lf 927847081589604376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558553) (lf 909808494965243924) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 114360618450986) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 116558702747794) (lf 100067101294636) (lf 116558702747794) (lf 116558702747794)) (node (lf 11806492703664705568800) (lf 118760544919622) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1958119) (lf 972886383109128242) (lf 1958119) (lf 1958119)) (lf 3342661)) (node (node (lf 1319063) (lf 105565599039546) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 945847186716147724) (lf 44535523139655) (lf 44535523139655)) (lf 111830139851395719213236274) (lf 3473789))) (node (node (node (lf 2483134469) (lf 864770299735310352) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 74773166129160) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117540287063797563540) (lf 13288128548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224522429)) (node (node (lf 11745222791) (lf 774704904257503260) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124557991190806554) (lf 111057050353700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832803997) (lf 108863999754296) (lf 14832803997) (lf 14832803997)) (lf 3326229)) (node (node (lf 31338296188949) (lf 9297978762848117375020) (lf 31338296188949) (lf 31338296188949)) (node (lf 1728707) (lf 118761350226002) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 8117504242315940200504) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 2214797329) (lf 13825409102) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 1098976173398310924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724918087124272316500) (lf 548888))) (node (node (node (lf 13355835527) (lf 1134992876326060056) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 118760074706952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 1062957271447273508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007727)) (node (node (lf 114359947894926) (lf 7600923335263932383260) (lf 114359947894926) (lf 114359947894926)) (node (lf 68723570860077) (lf 13289119814) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 114362363281476) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 14698111115) (lf 963864884700430380) (lf 14698111115) (lf 14698111115)) (node (lf 5436399625) (lf 666607514057605128) (lf 5436399625) (lf 5436399625)) (node (lf 13429734148749317144620) (lf 972886384317087812) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3228003)) (node (node (lf 10773096719422698307588) (lf 16912449632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 102157552558725185994768402) (lf 990906273405468684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7986667575) (lf 12483584058))) (node (node (node (lf 92368641532038) (lf 11677319192) (lf 92368641532038) (lf 92368641532038)) (node (lf 31339772796967) (lf 111057050353676) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1098993765584617508) (lf 121510733439179) (lf 121510733439179)) (lf 2105473)) (node (node (lf 14161240211) (lf 11275075624) (lf 14161240211) (lf 14161240211)) (node (lf 864795044787617948) (lf 990893079467360312) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8929278100447367282850) (lf 115462680232016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 846764701413228692) (lf 11677859886) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14832771275) (lf 972880882732335112) (lf 14832771275) (lf 14832771275)) (node (lf 16040943791) (lf 972892982192259152) (lf 16040943791) (lf 16040943791)) (lf 3391859)) (node (node (lf 8486322024707362447522) (lf 9298086860234290741312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1744981) (lf 111060607123476) (lf 1744981) (lf 1744981)) (lf 16980599027) (lf 116561319559252)))) (node (node (node (node (lf 1138823) (lf 9297933711458680799248) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1135023662652325972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470319253) (lf 1098997066267262996) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672121417788)) (node (node (lf 9887652997286160605188) (lf 113256140750872) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 66524279136281) (lf 118757188689940) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 972878685990748202) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 869299194305118368) (lf 1098987173548294214) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 972885284000137272) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 1269903) (lf 12483231802) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 11945787404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515) (lf 3408255))) (node (node (node (lf 4630814725) (lf 954842293893496848) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884139) (lf 74773166325768) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834291348) (lf 1769508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104127525053)) (node (node (lf 44531361898509) (lf 7600842270470639566876) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393259) (lf 14496292900) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 120958627840056) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 10330428900450345598984) (lf 864785693971841068) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369674949) (lf 1098993770618060882) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 1062968271664152632) (lf 16040960235) (lf 16040960235)) (lf 3277149)) (node (node (lf 6509830161) (lf 14227996756) (lf 6509830161) (lf 6509830161)) (node (lf 5436465169) (lf 945857082320945164) (lf 5436465169) (lf 5436465169)) (lf 1135041812513980628) (lf 89620667432988))) (node (node (node (lf 7305658333200028598407) (lf 92367030124568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1062954524547579912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 990900775847247908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138689183988937637950)) (node (node (lf 1543675923) (lf 9298023790048298139676) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311901) (lf 1769567) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 129755526299716) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 51129237069845) (lf 94565516967980) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175328519692063694914) (lf 972870987127537672) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 9002956971651933814852) (lf 16980484325) (lf 16980484325)) (lf 3178861)) (node (node (lf 10773348923200854310916) (lf 7600923349557583544374) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410953392339) (lf 1098993765584617484) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 917539))) (node (node (node (lf 2885787659) (lf 13825064984) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 14496030732) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1062970465587003428) (lf 120410684874907) (lf 120410684874907)) (lf 8658067521)) (node (node (lf 15944596496403) (lf 7084369471799921393704) (lf 15944596496403) (lf 15944596496403)) (node (lf 1135012671898615964) (lf 990895278490615868) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315693605) (lf 134154378182736) (lf 7315693605) (lf 7315693605)) (lf 3522875)) (node (node (lf 990895282853224596) (lf 864786793483468846) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15906611403) (lf 1098997065461956616) (lf 15906611403) (lf 15906611403)) (node (lf 1076488969238724782) (lf 1098997070428012626) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342709)) (node (node (lf 22542605918217) (lf 981890278326222912) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 120956211920916) (lf 64327135158341) (lf 64327135158341)) (lf 16846315739) (lf 119859854442586)))) (node (node (node (node (lf 1335443) (lf 105562780467216) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 1135024762163822678) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704738771141) (lf 118758396182564) (lf 134704738771141) (lf 134704738771141)) (lf 139105067180253)) (node (node (lf 5301739535) (lf 119853210615832) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 516132) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043740) (lf 972886382572257322) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3375377)) (node (node (lf 5838675991) (lf 11543642156) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231119008) (lf 118760812568650) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 7674737348549831868472) (lf 15503777959) (lf 15503777959)) (lf 3440975)) (node (node (lf 1564823) (lf 117660629778496) (lf 1564823) (lf 1564823)) (node (lf 131405666967695) (lf 13288128524) (lf 131405666967695) (lf 131405666967695)) (lf 16846315699) (lf 10939924496))) (node (node (node (lf 107762072748165) (lf 79172354179088) (lf 107762072748165) (lf 107762072748165)) (node (lf 129754989961386) (lf 891817738707189768) (lf 129754989961386) (lf 129754989961386)) (node (lf 12618104422856248672278) (lf 909824986230177828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513899808129212)) (node (node (lf 10035389081661512728588) (lf 116558702215196) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9224227824150620029082) (lf 936839988334166054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 114361826410556) (lf 778319) (lf 778319)) (lf 3440927)) (node (node (lf 6107389979) (lf 927836087681400876) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 129756868477023) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 972886383780216892) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 12953329809) (lf 14362214486) (lf 12953329809) (lf 12953329809)) (node (lf 7584096337) (lf 118759872757772) (lf 7584096337) (lf 7584096337)) (lf 1135041812513980628) (lf 11544059948))) (node (node (node (lf 1677860873) (lf 864785690750451736) (lf 1677860873) (lf 1677860873)) (node (lf 102816619585683) (lf 6375637004) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376788) (lf 1062960569982205988) (lf 14564376788) (lf 14564376788)) (lf 2105535)) (node (node (lf 5570453523) (lf 963856088607408156) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 15838576735) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 120959567364166) (lf 1876131) (lf 1876131)) (lf 3408175)) (node (node (lf 51131384569869) (lf 1135001672419770412) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 108860778528776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 9003002007648207601732) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 88859811120682653817520134) (lf 963870383332311094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410819158163) (lf 1062970465587003404) (lf 120410819158163) (lf 120410819158163)) (lf 1693423836756623476) (lf 1335416))) (node (node (node (lf 11476885643) (lf 917528) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 105013292859412) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 114360350015526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657969249)) (node (node (lf 10182981046451145187346) (lf 927833889731887144) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 516143) (lf 945863680263340100) (lf 516143) (lf 516143)) (node (lf 1941733) (lf 134154512400466) (lf 1941733) (lf 1941733)) (lf 3473729)) (node (node (lf 221207) (lf 102266795671606) (lf 221207) (lf 221207)) (node (lf 15906611397) (lf 118757188075532) (lf 15906611397) (lf 15906611397)) (lf 13577380161132323242064) (lf 3449251)) (node (node (lf 12416524455) (lf 954876377143345230) (lf 12416524455) (lf 12416524455)) (node (lf 51132995510293) (lf 7674692292762348781588) (lf 51132995510293) (lf 51132995510293)) (lf 2072701) (lf 9663873040))))) (node (node (node (node (node (lf 155653) (lf 702640713149677584) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 8043744303011894837332) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704738771155) (lf 9002893894868871446548) (lf 134704738771155) (lf 134704738771155)) (lf 68727329366109)) (node (node (lf 15944059559941) (lf 100062001020952) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653868811560468630) (lf 882810540257738772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 101166478721066) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 117108525670533) (lf 783720899605282860) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 909835982755938374) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 134155183489116) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 778255) (lf 12214730806) (lf 778255) (lf 778255)) (node (lf 129757137682628) (lf 120952453365772) (lf 129757137682628) (lf 129757137682628)) (lf 7852679219) (lf 3375485))) (node (node (node (lf 2483101701) (lf 9664659472) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 138546787582064) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206549) (lf 12348489764) (lf 134705007206549) (lf 134705007206549)) (lf 141304224719037)) (node (node (lf 13892722831) (lf 92369446043676) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 107758515421220) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 14496972850) (lf 14832853149) (lf 14832853149)) (lf 3178773)) (node (node (lf 14429642887) (lf 819749696624312364) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 118761215221840) (lf 1614019) (lf 1614019)) (node (lf 1884328) (lf 8117477220718175928376) (lf 1884328) (lf 1884328)) (lf 3277139)) (node (node (lf 2214830097) (lf 138551351017536) (lf 2214830097) (lf 2214830097)) (node (lf 8191291231262545068174) (lf 14764703756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727597867109) (lf 89619862126608))) (node (node (node (lf 11208302727) (lf 981870486713761816) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 936823495659749384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 936852081955274788) (lf 135804250415303) (lf 135804250415303)) (lf 1056879)) (node (node (lf 87970662170760) (lf 138548935098396) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026781) (lf 12819300408) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 134153036005436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227941)) (node (node (lf 12550627475) (lf 954857686519414828) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 9126903816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 990910677894529084) (lf 68727060930667) (lf 68727060930667)) (lf 3514795)) (node (node (lf 1368227) (lf 138553095848026) (lf 1368227) (lf 1368227)) (node (lf 14027440272) (lf 1098987168514752524) (lf 14027440272) (lf 14027440272)) (lf 8121147479) (lf 11678277678))) (node (node (node (lf 79174032212100) (lf 94565516541976) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089973376418857106) (lf 103360468844556) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 118761349333028) (lf 67626072694859) (lf 67626072694859)) (lf 1958111)) (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472877) (lf 882810542673657912) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990891) (lf 120959835799626) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 103914654638229) (lf 116559910174766) (lf 103914654638229) (lf 103914654638229)) (node (lf 129207314800843) (lf 129751499767816) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 1098997069622706246) (lf 7449927727) (lf 7449927727)) (lf 3482023)) (node (node (lf 127005875314855) (lf 102262098362426) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 103364025614356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8389615707) (lf 927847087293972544)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 116556286394452) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 8117513229723985657876) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658419804)) (node (node (lf 9887652990688889487364) (lf 105559559241752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023607) (lf 936830092729516052) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 14496907306) (lf 68725987057749) (lf 68725987057749)) (lf 3293443)) (node (node (lf 116558232961156) (lf 102266124582956) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171361) (lf 118760544133190) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023655) (lf 990910677223440434) (lf 2023655) (lf 2023655)) (lf 3162439)) (node (node (lf 1319055) (lf 116560715481146) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 990883183660941324) (lf 61028197556295) (lf 61028197556295)) (lf 16577896691) (lf 3539325))) (node (node (node (lf 4630618117) (lf 927820694518611984) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 860268901815189512) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002018649834406036) (lf 13556596772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664527069)) (node (node (lf 13892706439) (lf 9297933718055750565916) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 114355585286180) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 111063023042616) (lf 139103053717661) (lf 139103053717661)) (lf 3424537)) (node (node (lf 31337759285257) (lf 7600923344060025405484) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 118761349439570) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 8707800052675719594040) (lf 7315742795) (lf 7315742795)) (lf 3359067)) (node (node (lf 4362346521) (lf 138552290541646) (lf 4362346521) (lf 4362346521)) (node (lf 1712209) (lf 882806686598234124) (lf 1712209) (lf 1712209)) (lf 13724936101522781798484) (lf 105564055535640))) (node (node (node (lf 11208417415) (lf 11274616856) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 118756383383560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 1098986069003108388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007711)) (node (node (lf 936836693155233928) (lf 7896071240443822080028) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860061) (lf 13556768842) (lf 68723570860061) (lf 68723570860061)) (node (lf 827459) (lf 115461874925636) (lf 827459) (lf 827459)) (lf 3162407)) (node (node (lf 14698373275) (lf 963864886311043116) (lf 14698373275) (lf 14698373275)) (node (lf 5436383241) (lf 81372987424776) (lf 5436383241) (lf 5436383241)) (node (lf 13429788191944845590572) (lf 972891881875308612) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260771)) (node (node (lf 10773348923201055662114) (lf 983152) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 102158438002440724053245970) (lf 118761349333004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279) (lf 12886237248))) (node (node (node (lf 92368641532036) (lf 12214255640) (lf 92368641532036) (lf 92368641532036)) (node (lf 65424767508519) (lf 114355585286156) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139091) (lf 120960775323684) (lf 138003542139091) (lf 138003542139091)) (lf 8658067577)) (node (node (lf 14161436819) (lf 11275206696) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730668) (lf 1098983324787834936) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876069) (lf 14497218640) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 990879889489084564) (lf 11677925422) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15906513099) (lf 8707709954294892953608) (lf 15906513099) (lf 15906513099)) (node (lf 16040911055) (lf 990910679236706384) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 8486322021408760414342) (lf 9298113881832055013440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995625029) (lf 114359142055956) (lf 51132995625029) (lf 51132995625029)) (lf 16980599019) (lf 117658683703382)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810658) (lf 1135023662652391508) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510599237829) (lf 9003001981259928535060) (lf 121510599237829) (lf 121510599237829)) (lf 139105067245805)) (node (node (lf 1171471) (lf 113257214492696) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 990873288258060308) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492374438441861204) (lf 7674692304856976687146) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260685)) (node (node (lf 1677910035) (lf 117659287601196) (lf 1677910035) (lf 1677910035)) (node (lf 1153027620231151800) (lf 936859779543466058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 8117450199120411656248) (lf 16040911015) (lf 16040911015)) (lf 3260747)) (node (node (lf 1564827) (lf 138550948364346) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 12348489740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880275) (lf 3506559))) (node (node (node (lf 10000343173) (lf 9298113855443775946768) (lf 10000343173) (lf 10000343173)) (node (lf 12617883818) (lf 860285394489851912) (lf 12617883818) (lf 12617883818)) (node (lf 1761367) (lf 14764703780) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228)) (node (node (lf 44532435656717) (lf 100066027552796) (lf 44532435656717) (lf 44532435656717)) (node (lf 102816351084699) (lf 120952655151140) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 129754720993336) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 10330428900450345582600) (lf 864785694508711980) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14295801989) (lf 120960776134748) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 1098997068683182136) (lf 16846266603) (lf 16846266603)) (lf 3293533)) (node (node (lf 6510092321) (lf 14228062292) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 118759604289548) (lf 62128917192783) (lf 62128917192783)) (lf 138554908754148) (lf 11274616867))) (node (node (node (lf 1122313) (lf 783720896249823256) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1062924286098661384) (lf 1466419) (lf 1466419)) (node (lf 14564376788) (lf 945866977925742628) (lf 14564376788) (lf 14564376788)) (lf 2105595)) (node (node (lf 1812111379) (lf 927827291588378652) (lf 1812111379) (lf 1812111379)) (node (lf 68723570745373) (lf 1827032) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 134153572876356) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 33537050976269) (lf 94566053838892) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175256455500754599946) (lf 101164197019656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 990910678431400004) (lf 15906676909) (lf 15906676909)) (lf 3244397)) (node (node (lf 1368103) (lf 864791191529979958) (lf 1368103) (lf 1368103)) (node (lf 133605092925651) (lf 120960775323660) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 1335408))) (node (node (node (lf 5033271307) (lf 14227767320) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 14496292876) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1098999263142838308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034801)) (node (node (lf 15944596496389) (lf 819747499211669544) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 1062952873400983612) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 14497235026) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 270359) (lf 954858786567913518) (lf 270359) (lf 270359)) (node (lf 14832771269) (lf 81366276538380) (lf 14832771269) (lf 14832771269)) (node (lf 13577380161132323242064) (lf 9003002015344788996178) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3252619)) (node (node (lf 31338833158153) (lf 105560633245760) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 129752305074196) (lf 46734814781461) (lf 46734814781461)) (lf 16846250203) (lf 10939662432)))) (node (node (node (node (lf 7158066364012550996100) (lf 116557896908816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 119854284406874) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 990883183660941348) (lf 119311307415701) (lf 119311307415701)) (lf 139105067180221)) (node (node (lf 5301985295) (lf 1135026961187029016) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719529) (lf 1564708) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853205) (lf 972891880130478122) (lf 14832853205) (lf 14832853205)) (lf 3440913)) (node (node (lf 5838921751) (lf 11543707692) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 990902975072010314) (lf 565315) (lf 565315)) (node (lf 1884388) (lf 972886383511781432) (lf 1884388) (lf 1884388)) (lf 3457359)) (node (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 13556596748) (lf 131405532717255) (lf 131405532717255)) (lf 16309182643) (lf 9664225296))) (node (node (node (lf 1105927) (lf 1134986279256850448) (lf 1105927) (lf 1105927)) (node (lf 15839232173) (lf 891787499385962504) (lf 15839232173) (lf 15839232173)) (node (lf 12618104422856248573974) (lf 118759201587236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9335178535360133824700)) (node (node (lf 10035389081661512728584) (lf 119857237147676) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9224227824150619963546) (lf 12819185706) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 115461338054716) (lf 1827035) (lf 1827035)) (lf 3490079)) (node (node (lf 10537361555) (lf 927836089292013612) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 134154915668084) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 8707755018878469062716) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 303139) (lf 14362280022) (lf 303139) (lf 303139)) (node (lf 6510223377) (lf 118760409694220) (lf 6510223377) (lf 6510223377)) (lf 138554908639444) (lf 11543273516))) (node (node (node (lf 2751602697) (lf 927836086473162776) (lf 2751602697) (lf 2751602697)) (node (lf 133603213598867) (lf 93464864047116) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777878) (lf 1098989367538040868) (lf 1777878) (lf 1777878)) (lf 2056439)) (node (node (lf 10134659219) (lf 981870487116922908) (lf 10134659219) (lf 10134659219)) (node (lf 103916399599773) (lf 16375513183) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 85837127663781805736280084) (lf 1135001672419835948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 111059801817096) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 9003074065242245660740) (lf 7584211051) (lf 7584211051)) (lf 3375473)) (node (node (lf 100617059377319) (lf 981884780768084022) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 1098999263142838284) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259515448) (lf 983107))) (node (node (node (lf 13624369291) (lf 983064) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 81370236092436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 14496874534) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969217)) (node (node (lf 10182981044251920580612) (lf 92366493712424) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581247) (lf 118760409915460) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 14765719644) (lf 2007269) (lf 2007269)) (lf 3506497)) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 1062970472298791108) (lf 294924) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1657395039200723024) (lf 3506553)) (node (node (lf 11342766217) (lf 963883576398102606) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045589) (lf 972880883537641492) (lf 64327672045589) (lf 64327672045589)) (lf 68727732084845) (lf 79171279847440))))) (node (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 963886874932985940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 972891878654083092) (lf 119311307530389) (lf 119311307530389)) (lf 68727329366077)) (node (node (lf 24740957921293) (lf 100063074762776) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 891817739512496148) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 103365502009386) (lf 68725718605909) (lf 68725718605909)) (lf 3187075)) (node (node (lf 85771907383428) (lf 783720901215895596) (lf 85771907383428) (lf 85771907383428)) (node (lf 96718788228421268288241696) (lf 936857580520210502) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 134156257230956) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 86441664369572614215221262) (lf 12214796342) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129757137731780) (lf 129749620129804) (lf 129757137731780) (lf 129757137731780)) (lf 7986896947) (lf 3391869))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723179) (lf 14497079391) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470204565) (lf 12616957988) (lf 134704470204565) (lf 134704470204565)) (lf 141304224653533)) (node (node (lf 11745222795) (lf 94568469331996) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 108864469516324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 103366441533496) (lf 139103053766813) (lf 139103053766813)) (lf 3277077)) (node (node (lf 14429905047) (lf 819749697698054188) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 990906273606893648) (lf 1630403) (lf 1630403)) (node (lf 1867944) (lf 7748569360841078079544) (lf 1867944) (lf 1867944)) (lf 3293523)) (node (node (lf 4362346525) (lf 13825212494) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297806) (lf 15838576652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867093) (lf 1134996725959720976))) (node (node (node (lf 13355786375) (lf 85768349646872) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 945860934235734024) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 118759872757796) (lf 135804116164807) (lf 135804116164807)) (lf 1056863)) (node (node (lf 936836693155233928) (lf 7084369465202851627036) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723839311931) (lf 13154902084) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 108864805060676) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260709)) (node (node (lf 14698111123) (lf 954857687056285740) (lf 14698111123) (lf 14698111123)) (node (lf 5436399685) (lf 882780298318807048) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930661) (lf 1062968271932588092) (lf 68727060930661) (lf 68727060930661)) (lf 3539297)) (node (node (lf 1400995) (lf 917600) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 118760812396556) (lf 1728595) (lf 1728595)) (lf 8121147447) (lf 11677491246))) (node (node (node (lf 756683911430455428) (lf 94566053412888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8929061901273685835922) (lf 107758515421196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 990907372917112868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472861) (lf 891817741928415288) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 129755928952906) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 121506840682645) (lf 119858445107246) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 134149546344456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 972891882277961802) (lf 7449731119) (lf 7449731119)) (lf 3506545)) (node (node (lf 100617059360903) (lf 927847082797678656) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 107762072190996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8389615675) (lf 113260637192270)))) (node (node (node (node (lf 1204357) (lf 7822194185559232315408) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 1135023662652194900) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 9002956945263654748180) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658419772)) (node (node (lf 9887652997286160605194) (lf 105560632983576) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339772715033) (lf 945837291984273428) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 129753781469226) (lf 53332555767837) (lf 53332555767837)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 105564659515436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197728441) (lf 990900776048754758) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892551) (lf 7231970454783723536440) (lf 1892551) (lf 1892551)) (lf 3424585)) (node (node (lf 1564833) (lf 12483035194) (lf 1564833) (lf 1564833)) (node (lf 43435743043599) (lf 1098969576328445964) (lf 43435743043599) (lf 43435743043599)) (lf 16846332147) (lf 3359103))) (node (node (node (lf 2483200005) (lf 927820695592353808) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 666607518017028104) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 13959299108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664527037)) (node (node (lf 13892968591) (lf 95667980976156) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 115455096930340) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 114361557975096) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 10330320810210796666888) (lf 7822284272944942678060) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6778691653) (lf 990907373118521426) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 972892980581646392) (lf 7315742763) (lf 7315742763)) (lf 3178845)) (node (node (lf 6509830169) (lf 119860995244116) (lf 6509830169) (lf 6509830169)) (node (lf 6510223439) (lf 891813885987192844) (lf 6510223439) (lf 6510223439)) (lf 139104664576213) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 819747494782369816) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 990896930509520904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 936857579513495588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 974959)) (node (node (lf 114359947894920) (lf 864776896805077020) (lf 114359947894920) (lf 114359947894920)) (node (lf 35738221912093) (lf 13959422032) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 14497120324) (lf 942187) (lf 942187)) (lf 3211559)) (node (node (lf 1286173) (lf 9298122878036193493036) (lf 1286173) (lf 1286173)) (node (lf 180325276221448) (lf 9127100424) (lf 180325276221448) (lf 180325276221448)) (node (lf 16980484331) (lf 972892981386952772) (lf 16980484331) (lf 16980484331)) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 16912449648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438020455122562727954) (lf 990907372917112844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247) (lf 14631067738))) (node (node (node (lf 1138699) (lf 12482723864) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 115454224359436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 129756868476964) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569)) (node (node (lf 7748434236364146507923) (lf 11275272232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730652) (lf 882808887433527356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 120960238452816) (lf 7852630117) (lf 7852630117)) (lf 3440955)) (node (node (lf 990895282853224602) (lf 138550143057966) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14832722117) (lf 972891877848776712) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 1098997070293794896) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 8486322024707295297670) (lf 963875879816708160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 115458653700116) (lf 64327672045651) (lf 64327672045651)) (lf 16980599003) (lf 117660831187030)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 981902372954128470) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007239381) (lf 11140382756) (lf 134705007239381) (lf 134705007239381)) (lf 139105067245789)) (node (node (lf 1140973575) (lf 981901273039798296) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023593) (lf 1062930883168428052) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839366271999406669852) (lf 972880885014036522) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293453)) (node (node (lf 1677910023) (lf 119858310889516) (lf 1677910023) (lf 1677910023)) (node (lf 9445602264933595545760) (lf 945866978798223434) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 9002893914660080746552) (lf 16577781959) (lf 16577781959)) (lf 3342667)) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 114912858300615) (lf 12616957964) (lf 114912858300615) (lf 114912858300615)) (lf 16577880243) (lf 734172510832263184))) (node (node (node (lf 13221568645) (lf 963849491537641488) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961386) (lf 860288693024784392) (lf 129754989961386) (lf 129754989961386)) (node (lf 65426781003847) (lf 15838576676) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345131196)) (node (node (lf 82209907356971112272592904) (lf 102265050841116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 138001260109995) (lf 129749620613156) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 134152767569976) (lf 778331) (lf 778331)) (lf 3522845)) (node (node (lf 3959660571) (lf 9298023798844391161900) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 120960775348316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 972885284268572732) (lf 15906726091) (lf 15906726091)) (lf 3342685)) (node (node (lf 10805813393) (lf 138552693194836) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 990893079265738764) (lf 53331750412305) (lf 53331750412305)) (lf 138554908754132) (lf 11274838056))) (node (node (node (lf 22541666164743) (lf 11543085080) (lf 22541666164743) (lf 22541666164743)) (node (lf 11289920813158002606098) (lf 1098983321566609416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564376788) (lf 118760812396580) (lf 14564376788) (lf 14564376788)) (lf 2105591)) (node (node (lf 3422724115) (lf 927827292662120476) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187757) (lf 14764728412) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990885) (lf 114362497499206) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 51129237020685) (lf 1135001672419639340) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328513094792527882) (lf 103363220307976) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 1062968272469459012) (lf 16980484269) (lf 16980484269)) (lf 3260781)) (node (node (lf 56628540137479) (lf 864791192066850870) (lf 56628540137479) (lf 56628540137479)) (node (lf 118211795902611) (lf 129756868476940) (lf 118211795902611) (lf 118211795902611)) (lf 1112522164304265398) (lf 917571))) (node (node (node (lf 5033517067) (lf 14630469656) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669491) (lf 120952655151116) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1099008059235991588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034785)) (node (node (lf 46731190542357) (lf 864783495485456424) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 909834883244310596) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 120960372670546) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 270351) (lf 9298113871936450363438) (lf 270351) (lf 270351)) (node (lf 15906513093) (lf 9932275724) (lf 15906513093) (lf 15906513093)) (node (lf 1657395039200723052) (lf 1098999269853921372) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375481)) (node (node (lf 10920724715757726105608) (lf 1135012667535917120) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 64327135158293) (lf 134150351650836) (lf 64327135158293) (lf 64327135158293)) (lf 16846119099) (lf 138549404860512)))) (node (node (node (node (lf 1089541) (lf 119856431841296) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 119854821277786) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704738771093) (lf 11408850980) (lf 134704738771093) (lf 134704738771093)) (lf 139105067049149)) (node (node (lf 9731956875) (lf 7516979224) (lf 9731956875) (lf 9731956875)) (node (lf 12886417590) (lf 778276) (lf 12886417590) (lf 12886417590)) (node (lf 139103053766869) (lf 101167015591986) (lf 139103053766869) (lf 139103053766869)) (lf 3457297)) (node (node (lf 12282159251) (lf 138550008840236) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 1062960569982378058) (lf 581699) (lf 581699)) (node (lf 15436906664) (lf 8707755016679445807160) (lf 15436906664) (lf 15436906664)) (lf 3490127)) (node (node (lf 8191210140627507527822) (lf 12885688384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 13959299084) (lf 113813078204559) (lf 113813078204559)) (lf 9224480056519836713138) (lf 837759150552727568))) (node (node (node (lf 4765048839) (lf 10469212184) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 909832137216704520) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 891813885987192868) (lf 119311441748167) (lf 119311441748167)) (lf 9445872510601273245884)) (node (node (lf 10035389081661512712200) (lf 10469769244) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9224227823600260169882) (lf 11409285162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 14497054780) (lf 1827031) (lf 1827031)) (lf 3522847)) (node (node (lf 10537361547) (lf 9298086849239174463532) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 1062970465587028060) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 972888582803505212) (lf 16846250155) (lf 16846250155)) (lf 3440993)) (node (node (lf 319523) (lf 14630518874) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 945864778902454284) (lf 7583965201) (lf 7583965201)) (lf 2023543) (lf 864785697394393132))) (node (node (node (lf 2751668233) (lf 954857684640038936) (lf 2751668233) (lf 2751668233)) (node (lf 837769598262853778) (lf 1564684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777876) (lf 945870276460675108) (lf 1777876) (lf 1777876)) (lf 2056431)) (node (node (lf 10403094675) (lf 85769423945756) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021037) (lf 882803389875388466) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 134153707094086) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 85837127663781805736280076) (lf 100067235512366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772278987) (lf 114358336749576) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 972891882009526342) (lf 7584211047) (lf 7584211047)) (lf 3408241)) (node (node (lf 96218610196615) (lf 100063611977782) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 9932406804) (lf 120410953375891) (lf 120410953375891)) (lf 1693419988264583224) (lf 1597560))) (node (node (node (lf 13624500363) (lf 16912449560) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 9932890132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 7674674288259443916838) (lf 1810525) (lf 1810525)) (lf 8657838145)) (node (node (lf 10182981046450943836164) (lf 95669054717996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564859) (lf 990899676537126980) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 15839461484) (lf 1876165) (lf 1876165)) (lf 3522881)) (node (node (lf 778267) (lf 116560447045686) (lf 778267) (lf 778267)) (node (lf 120960239354052) (lf 114354578292748) (lf 120960239354052) (lf 120960239354052)) (lf 1657395039200706640) (lf 3539321)) (node (node (lf 12416524425) (lf 981897974907617358) (lf 12416524425) (lf 12416524425)) (node (lf 64327135043605) (lf 7748515297854340235284) (lf 64327135043605) (lf 64327135043605)) (lf 68727732019293) (lf 79172353589264))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756683908678221840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 981901273442500692) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785989) (lf 8117504222524730900500) (lf 121510330785989) (lf 121510330785989)) (lf 68727329235005)) (node (node (lf 80999653353768227677749252) (lf 100063611633688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953558569) (lf 891794096455729172) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 107763548586026) (lf 51133398294557) (lf 51133398294557)) (lf 3260675)) (node (node (lf 954848892909928580) (lf 9297942734051098345516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11806492703664705601568) (lf 945864779774967878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 972885283597484082) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 1319067) (lf 138550679928886) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 134148203511820) (lf 1695823) (lf 1695823)) (lf 7718199347) (lf 3416479))) (node (node (node (lf 1409392645) (lf 837748701971038224) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 105012487356424) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406084) (lf 13153894436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304224653501)) (node (node (lf 13892706443) (lf 7822194192156302082076) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 108858027065380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 107764488110136) (lf 16980353237) (lf 16980353237)) (lf 3293461)) (node (node (lf 963870385950048390) (lf 819749698234925100) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 1062963868517261392) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 972891881070002232) (lf 1925227) (lf 1925227)) (lf 3359063)) (node (node (lf 6509830173) (lf 13825343566) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125265038) (lf 16375513100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306045013) (lf 286744))) (node (node (node (lf 11208351879) (lf 85769960259608) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 945830694914506760) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 118760409694244) (lf 118211661586583) (lf 118211661586583)) (lf 1007735)) (node (node (lf 114358941237384) (lf 819740902141902876) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064438813) (lf 13154115652) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450596896) (lf 111063828348996) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3309861)) (node (node (lf 12550627467) (lf 9298113870836938735660) (lf 12550627467) (lf 12550627467)) (node (lf 4765294601) (lf 118756382703624) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930605) (lf 1098997068951617596) (lf 68727060930605) (lf 68727060930605)) (lf 3162467)) (node (node (lf 1466531) (lf 983136) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 118761215098892) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986798647) (lf 12214362166))) (node (node (node (lf 92368171745412) (lf 1135001672419213336) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 108858027065356) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1062964968028782628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445859000902036996286)) (node (node (lf 12013756563) (lf 116559507521576) (lf 12013756563) (lf 12013756563)) (node (lf 139100905906333) (lf 118760075100216) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990819) (lf 134153975529546) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 121508719730837) (lf 11677728814) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027415749) (lf 972875385174114312) (lf 14027415749) (lf 14027415749)) (node (lf 16040943823) (lf 990910678834053194) (lf 16040943823) (lf 16040943823)) (lf 3539313)) (node (node (lf 127005875364007) (lf 927847083871420480) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 108861583835156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8255135803) (lf 116559172075604)))) (node (node (node (node (lf 1335429) (lf 774698307187736592) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 116556286525524) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 990910675210174484) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658288700)) (node (node (lf 9887652997285959254020) (lf 105561169854488) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524279136297) (lf 118760074805268) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 7231952432688632627242) (lf 68725987057693) (lf 68725987057693)) (lf 3178765)) (node (node (lf 116558702747780) (lf 113261241024556) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197728417) (lf 1062958370959122502) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892519) (lf 7453367412465659838520) (lf 1892519) (lf 1892519)) (lf 3162443)) (node (node (lf 1269911) (lf 12483166266) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465414) (lf 11408850956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662547) (lf 3383707))) (node (node (node (lf 4630683653) (lf 954842292282884112) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 105012487553032) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002017000365523092) (lf 14093533220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664395965)) (node (node (lf 1187857) (lf 7084333436405832597532) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 14497079332) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763703452) (lf 14497022008) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3522841)) (node (node (lf 10330428900450345598996) (lf 864785692898099244) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 1062964968028889170) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 990910677626093624) (lf 7181262891) (lf 7181262891)) (lf 3244381)) (node (node (lf 4362346513) (lf 14227865684) (lf 4362346513) (lf 4362346513)) (node (lf 7583965263) (lf 936849882931986444) (lf 7583965263) (lf 7583965263)) (lf 139104664461525) (lf 927831143905607708))) (node (node (node (lf 13356032135) (lf 864783491727163416) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 990866691188293640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 118760543928356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 909407)) (node (node (lf 1204243) (lf 864776897878818844) (lf 1204243) (lf 1204243)) (node (lf 68723839311917) (lf 1769663) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 120959433146436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424553)) (node (node (lf 15944730714125) (lf 981879283209945132) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 118756382900232) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 8117513256112264724548) (lf 15906726061) (lf 15906726061)) (lf 3342691)) (node (node (lf 10773348921001831055364) (lf 16912449656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 1062964968028782604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781975) (lf 1335392))) (node (node (node (lf 1006739467) (lf 12885426200) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407757334) (lf 115455096930316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 134154915053604) (lf 138003407855819) (lf 138003407855819)) (lf 8658067553)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (node (lf 1135011022429847708) (lf 909830485197799484) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693637) (lf 129756331606096) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 990895282651873428) (lf 7600923345159537033262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15906463941) (lf 1062968268442927112) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 990910679370924114) (lf 16040714415) (lf 16040714415)) (lf 3309941)) (node (node (lf 1384489) (lf 963875880890449984) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 14496727060) (lf 51132995624981) (lf 51132995624981)) (lf 16980598971) (lf 119857706958938)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 117655261151318) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510599237781) (lf 936839987327189028) (lf 121510599237781) (lf 121510599237781)) (lf 139105067245757)) (node (node (lf 3154255887) (lf 1135023662652096536) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 1098983322371915796) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861148) (lf 972885283060613162) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326221)) (node (node (lf 3691192343) (lf 11543511084) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231151776) (lf 118760813355082) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 7453376419664914595896) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 1237135) (lf 116561118134336) (lf 1237135) (lf 1237135)) (node (lf 131405666967751) (lf 13153894412) (lf 131405666967751) (lf 131405666967751)) (lf 16846315731) (lf 774708755769425936))) (node (node (node (lf 13221666949) (lf 981863890047156240) (lf 13221666949) (lf 13221666949)) (node (lf 15839109290) (lf 882810539452432392) (lf 15839109290) (lf 15839109290)) (node (lf 47834326425623) (lf 16375513124) (lf 47834326425623) (lf 47834326425623)) (lf 9445872513900345000124)) (node (node (lf 10035389073414974177288) (lf 105563585773596) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9224227824150620029098) (lf 12819152934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 111063291478076) (lf 778327) (lf 778327)) (lf 3359007)) (node (node (lf 6107144219) (lf 7822347323339725979692) (lf 6107144219) (lf 6107144219)) (node (lf 5839118407) (lf 129756869156972) (lf 5839118407) (lf 5839118407)) (node (lf 15906726059) (lf 8707746011679214305340) (lf 15906726059) (lf 15906726059)) (lf 3318163)) (node (node (lf 12953329821) (lf 14362083414) (lf 12953329821) (lf 12953329821)) (node (lf 62127843434513) (lf 936852081955274764) (lf 62127843434513) (lf 62127843434513)) (lf 134706416615636) (lf 11543085091))) (node (node (node (lf 22541666230281) (lf 819749693805658136) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920815357025861650) (lf 81370235961356) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564376788) (lf 990902974870536228) (lf 14564376788) (lf 14564376788)) (lf 2105583)) (node (node (lf 5570207763) (lf 954848889352650780) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187741) (lf 15839256684) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 14497136710) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 51131384569877) (lf 94566053969964) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519691862294538) (lf 107761266884616) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598572) (lf 1098997069488488516) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342701)) (node (node (lf 88859811084653856798556166) (lf 9298113876334496874550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361361107) (lf 134154915053580) (lf 133605361361107) (lf 133605361361107)) (lf 66528440393785) (lf 983075))) (node (node (node (lf 11476787339) (lf 786456) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 129749620613132) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 101166210285606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034753)) (node (node (lf 83418980732527781374738436) (lf 927833888658145320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516151) (lf 936856481008582724) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 129756465823826) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 778273) (lf 963865984212058158) (lf 778273) (lf 778273)) (node (lf 15906611409) (lf 936830091722391564) (lf 15906611409) (lf 15906611409)) (lf 1657386792662171728) (lf 3424633)) (node (node (lf 101716168335497) (lf 1135012667536048192) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045637) (lf 972878684514353172) (lf 64327672045637) (lf 64327672045637)) (lf 9298289549712696230074) (lf 702640708586242064)))) (node (node (node (node (lf 872488965) (lf 9664462864) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1135026961187078234) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206597) (lf 936842186350477348) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085)) (node (node (lf 9731956871) (lf 8053850136) (lf 9731956871) (lf 9731956871)) (node (lf 12416630952) (lf 105015708942372) (lf 12416630952) (lf 12416630952)) (node (lf 121510733455517) (lf 107764085456946) (lf 121510733455517) (lf 121510733455517)) (lf 3490065)) (node (node (lf 14429642899) (lf 7084369473998944649260) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 945870277333106768) (lf 614467) (lf 614467)) (node (lf 15436906664) (lf 7674755362948341383224) (lf 15436906664) (lf 15436906664)) (lf 3162451)) (node (node (lf 1318945) (lf 12885819456) (lf 1318945) (lf 1318945)) (node (lf 131405532684431) (lf 14093533196) (lf 131405532684431) (lf 131405532684431)) (lf 2007157) (lf 864780748316999696))) (node (node (node (lf 9597689991) (lf 819740897712504856) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 909801897895477256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415315) (lf 936849882931986468) (lf 135804250415315) (lf 135804250415315)) (lf 1056891)) (node (node (lf 114908697059465) (lf 10469900316) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 882798991828877354) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 120958896275516) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 12550643867) (lf 7896161321232462676012) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 666607512983797768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 8117504244514963456060) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 352291) (lf 14630649946) (lf 352291) (lf 352291)) (node (lf 62128917192721) (lf 118760543928332) (lf 62128917192721) (lf 62128917192721)) (lf 8121147507) (lf 927836092177694764))) (node (node (node (lf 92918464454791) (lf 963864884028997656) (lf 92918464454791) (lf 92918464454791)) (node (lf 1089973376620322978) (lf 778252) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 118761215098916) (lf 1794139) (lf 1794139)) (lf 2023663)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 936846585403932722) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 114362765934666) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 103914386186389) (lf 102266258800686) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893197963) (lf 14496628744) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 990910678565617734) (lf 7584211023) (lf 7584211023)) (lf 3441009)) (node (node (lf 127005338443943) (lf 954865382027067450) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 93468420816916) (lf 133605092909203) (lf 133605092909203)) (lf 1693423836756623416) (lf 16912769148))) (node (node (node (lf 909820593553129611) (lf 864791188308672536) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653869361651925142) (lf 860288693830090772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 972885282792177702) (lf 53332555817045) (lf 53332555817045)) (lf 17249050817)) (node (node (lf 10182981046451145187332) (lf 7084333445201925619756) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564855) (lf 1062957271447494724) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 16376332404) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 188431) (lf 119858981978166) (lf 188431) (lf 188431)) (node (lf 129756332376260) (lf 115454224138252) (lf 129756332376260) (lf 129756332376260)) (lf 1990771) (lf 3187075)) (node (node (lf 101166412513416) (lf 113257214640206) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510599237843) (lf 972885281584218132) (lf 121510599237843) (lf 121510599237843)) (lf 70926889558125) (lf 1134986279256260624))))))
set_option maxRecDepth 524288 in
private def p23657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12cc26144c18966130219ac1b31a9d0ade17e82b686470c8c19a431585f60c52428c1c510a1389617e8e248a2f0ca428b4de1836237826e9c67d1ba538ee0dc8dea9bbf166c6ef4db7863636da3a9c4f10ea5376e25d8dda9b3313f46cc4d8d894a3632125c301049509461808250875312fc1d44211838a084210ac1c50429084e0e2821288e712ec2394365864e0d926c3c1c71b0d0e8e25f83a2874312fc1d043a7897e0e9a13ec2ff04f90a0617f828085070bfc14142bd85fa0af20f6c1c303d9085e0e28216848b01dc122425d838e0972130c1c704c10f9e19483e687c30ca41f04343864a0d0a228c4bd08a1113e25e844e889b12f4226427b85fe09ea13fc2ff04fd16ee05285ba9b170bf46c54265838e099212fc1c704bd098e0e382628433071410c4341864a0d0219ec32506790cfe192833e87cb0ca41f24449897a1122225c4bd08950c4e17d831286230bec188447b897611ea23bc4bb08ed11d625d847488f312ec23c4e17838a385a6f4c1b71bd136c625e8db09b9f071c6e74dbf85fe36fa0f5c1c303d538e63c387850c1d38de27d85b29c6b04bc719c73d0d571de43554e3181c20432717c4dd0b651b3e3bc86ce8dcb1de43724e2d827e05a2715c7070edd35ce353876e9ab302a4052801a9a9f12cc33e84c298132fc465f8153174523c616188f093ab27541fa83f117fd275660483fd1a990a36194828c91e312344274887826a056a43fc3f51a9d148627c85208d6b1bfc35a484f8366221a15bc5ef056d131e25984c6866b00d419a484d8e7a1dde3bc8776851f0a3c43f884f0516213243fc297052223c2147c299051e0a5443f48f58a1e1472479cc131ab20fcc6b943e38caa196c319428d8b360f8a143c28d050d223e6698bf507e633e21f1c0eb07c5221e259867d0986375c6c44851864e14fc27442b985fa0ae236ac52d00e2133c102874f0de61b52146c28d05260a24479428d91ea0a344ea4287910e2144143888e8a2f03841f245138a2e144c333425583820952714c22f16f5389e19480e107c538962f782b8862b19fc18a4e2386520f8a710c03300cd387e192850d068107a60e1850f03d138760da82df095a386215dc2fd0575386e17e85ef0575386609f816c9c2f14fc03e82169c2b06d4064424f8602093a709c2fb036e0c42708c24b0adb15b42b484e89c1f383c708897b052e2612708c28905222682707c87b10d60a2c4374e0d8cda183a705c02b1c1313bc19747078e6e1c1a703c0d7005a0fd46d98dad01f51a9e39b86a69c0b0a642d44e0389fe18b42d94e018c5e37fe20a85b49bfb0c6c0aa8db71b921c24354c6f30d5137ee26d84dd0bed37e626984d50bed37de33f86389beb0efc33c85611be71cfc6f8c7630ec215ea6f7c56105f2025c1204ded8f0a1e1c3ae4deb814203226f4c2e51bcf19fc18b43078cde0bcc0d982cf060d37962b085470af1378e33883049bc312cc33c83bf098936760dc83169ab713b46ce46dd8d4603363bf86dc818f03340c580c69897028c0624c49989213d42788d5a989331242768c4a9bbf03ac1f3426d85ee09b26e9c2f31ba5377637a86d78f1e1b5a63cc73b0d631e1c35845eb8bd617a427441f1985a31e40f88b5c86330bec18c4467826e119a1d2c4bf015a0e926edc5f107ae11da6ecc4b30366374c2628dd78df61d063a187409bab0b8c31a4dd383660c226e8c4bb05fa17d43334dcf8b3603ac1304dcd8142372e0dc80c282e3162c2db416f82de061c0b84dc3899e370c2a54dc987fa035407e468589fa344427d84f91a621a145d94dc78d1a1b0a6e2c6030a95370e3a8877f0e8d370630183fb0b551d4e0dd80291b811c3e29585488d1b1dcc3a946898d121db42d54685988208b40148d33037613ac0e8831b09d6135c26a86bf0d8e1a14346870f0e0e0cbc6db83e907ee0fc45fb8d2f1a5a03841f2845f08d23484039852b06ad370611681d09b7f174c092827e9b7b1c3c3bf87009b7705540474db98022002c0314db789e600bc1fe832e9b6b0fd406b80fc9b6713d40e84db18ba604942264daf81fa36b636286a58eb21a926d5c08f1b531c3c3bf868e8eeb177c371c6ad0e861dea087c18b0312093c32f828082130bdc08b85c504de177c371878f0ee901ae087800d021101a6035800900d107ae28781f904ee012c0f54da781b604126d2c52b0a95036e06e80db03390e962b783a4849b0c04126463d897e15bc1d4463b8c76194c31e4d7d838e35f26d1c4bf07493686328857b0f1a1e3c3ad4d9f8efe1c3a385c6850e151b463bf86d09b3b18142a547238d121c8a36fc6890dbd366e2a587818e1e1dfc3a846cd8f021b32124c3010491366620d8d968d971dfc3654d9786460cd26cac0e1080a04326c9c73f0d3b1d8c34e4d91836a05aa091c11f0246006a6c7c121023a006a18bc2fb062d36362f6814108ed362e16b81b7062d362617983069b0f037c130465980be018400d45bb8cb2195c104824c8b6b16ec26a85b49b0b2e3c1168c8c9b072dec61a8227183909160e18245042136061168ba69aff34441f58d2c9afb037c2c882609af706240c7816c96e7062c0c8816c969309c414e41cd837607325a0c0470096067259fcb41167e007c0118b72967f2d045a48029167d2d060108027005a2d026bcc225045630726bbc1b30609) (q (ReplayFast.packedGroup 6 0x272c33f89cf091e0ee417b8e01057e398a079c0f311da0afc4e586cf1c920b9416f82e71342246c33d89c70366362437d86f50df21a7c36b87611c52208c1df805b0aee08b405e4e299342272c33d891b132206d47144e4993960afc4608e491342069433d8e650df61d044e38e7f8772131a73ec35b08f139ee278822d0ea639be6e3854a9c9323047378e489c9f069c7274e4993960afc07986cf05c6246c16c8991138e392423e848d090626cc4e085ed1ca21492724c1a70cf204d417b873b0e821ac40ae822d043e1bbc3b282a70c9215d2367c9cb057e273c3368e73138e1b3c4d081b31b121bec3a08e49098d394e72983909c93272c1d583bf0766208c4d481b51c9139e61af807e8d9f272c4e78e73138e19b415f82e105ae246c4c885470bca39dc2bb875d0eb2184423e86ce909f17943bf856104061d6c36b86e9109e090273bc1b707560efc1d988231c9226a273ac1a910f539ce4e589cf0cda0afc4608e6f138e123c0d382f71c9a398c4d08e018a8e380448d4e718eca15ea737c9cb1cdb0ee44e34e6b86b639a60a585f508f1399e07a815a8c87197c227457d854e080412645778afa190c2bb4e65834a397a731c73b0e7e1d643b086110c9215ca72fc67b1b11392605180c881e7397c41180f31c920b944d082bf11da0b9c48d89c7036619f46c486f90ec21bd437486fb0d3e0b7c4c889cb1cc30efc02d80bd017615ec2be822702f619241534e5f81e6392417282e7138e0b7c4c88e5d836a268415f81b3123619f46c486f90ec21bd436b89cb1c53396c06483ab078238a272dc093014225ac2b082030481396634f86fa9caf02841264e558cfa3622729c34f070539462a885af0c65393e6f08c7902b9393633e8d891bae0bda724c8ed10f63924411805700d22d32725c0990721392646089c7034e39244e583b9185939261d58e478782272c4d486791c8b157c721c1f50af539062aa83849c7f1bf43b341f59aee131a079c1f508fa03cc4e789c70d9f122c24089b3138212ec0a0866f11da0afc43d805d035a38fc41183bb098e1cf439f87450d561a7437e86cf134202ec0bf81b706320a140984e3f90f606b433788ed036a05ac07781031c7e268417d8319050a04cc355873d098e0eac0638dc100cd38fe149876902661ab437d484f82f60a9a0fac0f3057e07d40db89c7109e26820fac87b139e23b415f89c70cde06b46a787450dfa07d44d086cf85261bfa0fac9cf138e19bc43d81ad1a9e1ce4374873d0d9e1aac476805d01e60afc16b89910bca0c6443d88ed050a0a7c098811102f2046415289bb04a6174c0fa81d3050538a64d4855f0af535de3a087648f2735dc05d40f381e61e4c476887b13420a4c611479391da21ec0798319037201a43c94e118ade0932700c73b0eb21ce437482bf05aa264409a85e5054e18441008541046d03ce14280f28faf02ec6bb857a81e723044e780f3091e271a079c8ed10f6017446081a1139e0afc61989c70cde353c618873d0e721cec22e8e011b920ffc355872b0d621d641f48c3717ba30bc098858101e603c40bc81150fae05723edc7230e091f5e4d9848f0cde1f6c3eb849b1382178c233860f0daa01cc2d4874f0d0d3826081816a9c0f18446fec7590e7537966f08de39b2602ea6ecc1411381372620b806a9b8b06dc18c4dc1807e01040ce46bb800e1aea3a6c1850e9936ce05c85791aef1a843b347938372208c02b8b4c8f23309c2798c368f1f0fc45f246f18de21d123c6c0eb0b36098a3c3cb6309de2d5a086c0090026043236ac60f09da18420dfc1bf0da91e161808e10898719d4261477f8cda37923bcc4ed1b811dce2768dc485e70bcc6ec4109852204223b6c1b71bd50a3e1158e28850f0a3c143476985e6378a3b1c1bb1c0d1d0e18d8e088e6f00bc6fe4467896a119a087c18d021d1c760168db2898b00bc6e441c983760722184c2f30611090617c8240840b06fc1024359863e0d6217bc4b3098909be17b826e83b306f40ec41d7837a075a121c2f9048508fe17c823e86ab0c7c1aa41cf8376073a0e5c1bb039507460dd81d084af070412b46ff85e635da182c2f306090cbe18d832e87970c841e54339863a0ce21e3c321078d0f3e19083ce87930c841e4439189720e4235cc6ff0d711bf637f86fc8de31bfc37846e78dfe1b9a357c6ff0d5d1a8637f86a0830b1d0c0c246b38e861aca379c7430e391a7e3a1869e8d5b1d0c35646c98de61b2234bc6f30d2d001e39b80068e671cdc39946958e6e1a52392c7370e491d863b187608e371d8c38d47298ef21ca2386c7790e1916263c385888eb31e1c3c246eb8f0e1baa3a5c78f0e951a2e3c7868a8e571e3c39547278f1e1c9a38bc78f0e2d1ba63c786e88e9f1d643b647318eb21cc2397c7730e5d1c463b987108d231dcc34847478efe1d1a341c77f0d051c7e3bf871e8ca31e44328474d8f2619423a5c78d0ca116263b48588899f1d2c26747498e92133a3a3c747099d1af63a784ce8d771d3426741858d76061235cc6bd03091ade35c81848d171adc0c240078d16001a343c687000d1a0e34180069c7b0d941ca838485530bd415442a585ea0a92153c2f5054d119625a8464887312dc21c443b896e10ea1c7c4b9071d0e4e25c839286a70c7c1a94357863e0d5a1a8c31f06a10f3619083cc9a9f) (ReplayFast.packedGroup 6 0x10864e588c110460894210891b010a2e72233ce07040e0c5c0c3818b1d39108646086df12d6271c0798225197219e44608b9d02b2054c6f08ced17d61ce439f87170e561d8423389a90abe02641c88579069e15041bf842100d5119e1d2856f015a0d3c1ad878b138226442f384668dbf03cc4e38225197219e45ce8ea102b23782343c7270e72131a12cc2590035045609d813d0cb1044e08a811304aa1b7c3434e47826a391a43dc13b027a006a112c9c7044a06b443d4225844a271a723c2cb1d35089672382249d57045c0984ea98372379a753c9cf01e63a02752cdf305ed3a8e0a0816c8faf016c3eb4e9f827e386a099c4c71c6604ca74ac561012e1ce439f86d70d3a1d846f78ea301711d5e34b875691db081c11945958b96199a183c565072109062ca8666847315941204225844a271c4e58679104639d474a4225904639d411289cb138e23b407987dd0fb208e448d8307139e37a425689a102de2dcc74f8ea5132204fc2f782b91c36037c1078ea71d5208a461a836b08f2270423f89b30206006c6158461185e10446e7863703ca3772754c6791d213a9e116822f18493a9648d867905823a42751c2270af13a7e726822918650c1e11c891b138e272c33c88231cea3a7c4d08e87060d3a7e11c891b1396151c41189c711da06dc6ec8db39bc21cfc3b085768473271c4e58679104639d411288ed01e636cc4d08239139e3a062aa823a9bbb195c127423981e608e45b98ddd13220b147484ddd827e3a7a11cc0f308fa0ddc7268239058a081c4c84db39396208c47680f3036e37a44e78dd91bc21cfc3b085770a8208ea112c22512d51a660228062844b272c411809711da271c33c877f13421d6c05c8db31d021a6436b8def044a3a8c48d475b8efe268433c85611d46246c6ee85790eb61d9c36b86fd1bde088c72a4ddd845e089c72a8ddd1bdd3a8e33c80f31d42131a3bfcde9139e06dc33c80f31bb2378439f8ea10ec21dfc48d4dd981e611f42408dd902d93a862b087390e7e1b5c3b08def0af208042a082389d271a0c35f81d09b67025c2b08db296ab0b443388d888ac70b2c2b14985891e19bc17b48ed938e272c41188c1130a19e447681a301e621ec02b806913762d540ac815316be2d846e48b4a9c0f081c3298657057606443c54985938e208c4c289a11d26273c4e38823034603cc4e58e07059a0b0c48d89911d4225ac04b8df51bc2056424180b913821a640a586d71c3608046f74ea18aaa393a703c8231396271c33e81a31c0d3a4e0d182d1091e3a0c4e54e4f840e08d24c2c0f310f6393c4e7867f06260a1414d89cb130a045c33c8e8a9c9f3a4c0c581870346123c33782f713961ce437486d701e6393c75082d30596246c4c88df51d3e25aa750c48f01e632fa74fc2071d3b1e2c32e82ba9c9f03cc1bb8e4f05a60b2c48d89910472081c1008def12d5393e0798e4f123608e41008def12d6081c4c881351d3717941534e9381e60c5c18886691d253a664d483ad138d3a5e29b82129ce71ca421d4e4580b202ea2bec09302f615f2079c9cb138e19e41dc8e4501e60b944d081b3057e381a3b6c5ed028239f2079c9cf138e272c079876d134206cc33c8e8713420afc72f476d9c8a0b8448d854705ae264433c82bf109e25ac3b683c1135221ec2af81ad03eb07d42bc40f3939e272c4e38679057e208c0d880f31342381e7438e5e81e719e472280f3057e1f743ec82e105ae06dc48d89910a8e1794427896b1c0e11f42458481136627040a08e091ce60c64749c87b050a0a6c4c281171d1706c402c8e89898e38cc0984e738ca6195c23c84771c2e0f646ac824c9c0f19e47038de09c8b271c4e583b91c8a272a72dc249049e15a410b4e4591820afc74488c11ce63a4c0d38e971d16246c07982d90372264443d8319050a0a6c4c281171c8a19e4263873d0e721aac36b81311cb6014c0654e458cf2069c1e08e4513513a5e74b89c68d371aac34d4e979046272c4608e8b123619e41df808503463a5643d89bb80b226ec05e4e939ce6230415f867f1d133a244d04e919d0e3952745ce8b138d3a3e03080c69d1b363c1404e8b93960ee44608e7305c6272c4d082bf1d1319ec0d28e651d0f1bec3a084c69d0b026c1c94e63877e131a727c48f0b8d1b562fa847a8da3123c2a3866f034e398c17b45c7834e0efc0428de11c9e1cfc0bd869d0171158e2f2813505ea123c33781a709661ce439d86e90d621d6415382a502b60574308860f0daa01c4296858301aa15243a886d1019a1d1c10282550b8e158c3a54e83877e3932725c55f1c953a0604b8d891cb202e23c5c20704991ad635a878a9cff04e42f382a69cef096413d4e61843208da72ec0a11c29392604980a3048215944d44e29817626ee34e873f098d1b3e28683a0871f068443d40f391da0afc4e580f30cd2271c367838f13421a040d98d8905be0b9c37d86f50df2264448d869f0dd21d844dd8e61104526ee1c789c701e61b3c34082df13220b9c72e438f8d9e271c07986530cd2272c15f867f05c20b5c4e7891b1322151c2f28e770aee1d943ae86f30eb2184423e848b090226cc4e0814108ee11e41e8834f06b626ec4d483370abe0e3a700c14108f11b3e4e380f30cd2272c15f88c1034e1b3c4d08e650df61d0473f46cf938e23040d380f30cd2))) (q (ReplayFast.packedGroup 6 0x1b1438f86a70e0e1d3c6db8a3709fa29246cb83e90802104c5228a4d0b02035c6da85ab09120f32517c2ff156e0c040f481ef03f61464332819b031a295455084f5154a2abc51b8a39145e073c3638707065e0d141fb8a41149a0da40618b0987520f0a557ca55154213d417f8ab7060207a40f78023039e2a840118aa514aa13d455b82ff0602143c0f6801300121b1c3838ac51e960cba552cab705fe0c0428781ed001236645528a4985fe2adc18081e903f62922552caa51542008c17f8ab70602295428781ed001236641b9837506ce2ccc7668b37162e180c6e34aa5956e0bfc180850f03da00246cc851916120d245904aa1956e0bfc180850f03da00240f481fb0a322a947a18aa11b322aba52ac2ff156e0c0428781ed001229546cc8b3b00260024212810a94ab2b1452a8ab6945f00c40128a2e94ab0bfc180850f03da004c00481e903f62c4452a810b083a2922588c5191e920d1c5884f4b87d2042a7a4c2ff0602143c0f68013001214641a38b09083a042a7a3c4fb0a353c7617e82ff1e3a09942c88b309e8b0bfc17d8e0e9e870d1c5174ac9868e2b22572c2ff060207a40fc81fb146a14641a38ae49e830a4414b891e9e5f0bf417f830104263cbc1084f3f82ce041a371c6e3025d3cf63a785a89e77138c2d94f398b1e03842088e229e6f0024009810a9e6b01c40454f3385fa0c04798c53f00fa086253cc023004229e228cc2ff0602146402781ec9e5f136c796c01103d9371e27881d11b8e36921dbc6bf0d8e1b0c6cf86950d1a0d5404583b70a913cae0398f209e5301141a14f2780e6023a792c43d08a93c8e383832e9e431b1c34a808e9e3f163c2d84f1d85fa0bfc075859b04c93c6e01b8d989e33072478bc6910115249e4998289124d3c5617e83011d2d381670280fa93270b0c4c94f138ee61d5c0474f1180e2023a787c01702151a4634886c2871f00dc1c74f0d85fe0bec14e4f0b89f616da784c8b7116a0b144614dad805a03ec6d681ce9e0f10f47134f058a1a0d0a781c58701b20f2a780c0e102153bfe43a848110f93bf6281841906453bee0e885a91df31d3c3624ef7806e365a77ac5830b513bce27e83229de3163c28b4eef85ea17943a54eed831606440b443df89ba0d041ef4599838a070c12543df87be1142120c59904813bae2f2861092d7006c6ac896a9dd300b40e44ee78b5a16bc2b6424d849a093c10581df09d13b960c58da2860f026c1834391836202641c884c69dc706d40b64ee1829617d423b4133835a01641dd81329dbf027404f801a9cb3396418442a5826a17941524edd8ba20a0a76dc66f09020bda76cc2e1062d10e608c85c308713b5e36486bc9dab0ecc42d4ed38e7a1cfc3bb87610bbe19342b946e7898e3b44373874491ab0ee41d688d49d930a447644ed18522045c2e2826e9d9f2e4c1168c2296f3055c0ac8b789d9b30c467e822d17413b2e0928450909312044244131835a04c2490c11702322482764c1171d8904ee09d816881d303a4072819c80cf00d40334ec782da386409e82169d8b19d4744c1ad1d113b0e17e813f03393aae02c8eaa9d8312a47048e6d00351b7e10a85670dbd3afe10f8a9a9cf304f40538e789d7b30945ca821f19093aee16082031cfd3ae60b180da9d6f14dc10a4e9f85be3a7a72ac1b31ca91db6250876c9d6b0b9c7404eb3827e3892758c5910b6d14962f382a68a47148c26885249d5f0d941c14ead930a364c05c41e5815207941274e29836238a2753c3d1089939f673e814504b93a8627f85b28db315bc36c4e9d80b204c273ecdcf1cfa097a74dc5e30c2126464c8815a9cfb166423b4e758066018a739c11d04f50e461c8871b8e361cfa736c13b020205aa6fec48b035a37f2726c0df04b93926092844e9bfb353c6fe860e9c2b2d8c1a38cda83bb093c0ee81e5053d38466ac824e8db302b412742a7840637bc36c82a69c0f05fc05d43a5874a385c3ec4dd986c2052423c4b558066273e03189cb802604124e0c35b1381271e73987189383194c32b89b388f226a60c88da293430a6c18c86550cae23024c8c6b30ddd1b6637586d88d6b1ad4307496b8412093248dc19108f123b608b812e9047076c12582490cbe208a460c1db049e208e0cb82808fbb1464027834288cf0b5423347d9815a38423c5c08b0eff1a5c38446d3800e1b4a079c0f313950e3e27d838e8eb700cc6e0801a81e739b407946df8a7e368a210c5ed1cf90e3e2128d96844b06cc72640f388420e3c0da822501e61f743ec8e15018e064404e809f02d200cc00d810108ba33aa1c7c38f118208940798cb9173a05640a98ced17d6129c035438f871e273a12cc20d04b10e3e1c78191030e08940648420871f23041c788c10dbe26144e346df8842089439c87450dae1bf45aa89a11c7625ac21081b9044a03cc0648d9d1972392432982cb04021dfa210c421044a246c079872688431084411875b0dbd1dfe15d89908eb7271c11280f3197226843ad896b11da26441628ea68eb708945ce8e750eb6272a36fc8c10842268411280f319720b4475344219046089407984210dbe246c393ccb9185a08a45ce46df81e606dc4e58de9138e1dfc4b584671322273c6ec8de10e721cac1128ced139e17940798cb9094612a44e089b30b6a04e42328cf107e21814664837919dd) (q (ReplayFast.packedGroup 6 0xa4443c4fcf808211427e6c4a10c65396e4f383ad13e51dd62e287751d550c1642483048493064472d82489f97126c1e884269f93394422e4fc78cea3f160d684c6969f2d3c6238347189d0e5e1cb804f809e387a7e1c28b10ad396e15780791cb53f0615782169f6319d47d84fb783563eda71ace35098d3efe486885503563edc48b443b866e10ea7dec1b31f6d3eee0798fb9921a0a5c42a46ff832e030a19ac3351bae1bfa7dbc67d1d0e1bfa7dac1b906313ece21c89129f633d242634faf83b60a027d6c69515c9024620a845c811b17142ef4001812200040464fab808a387a6cdc02b1b351d7e3bb875e9f5302841244fa7852e21e2519ca3301f93e960c3819101853e8e0da816884af160c06a82569f4303f4002808e9f3f06d40614f4d81aa1a1a588c3f51e9926ee0148b1092d716644b5424d8ada09320eec0a903b9130e0d489ba837f089c0df43b58cd6130a1c8c3b5072137f63378dfc9d5706a4755484f8592213a745c3bb1d153e562848f94826f120c09b477380521dca7cec02d039d3e6e1f78a34966306ec5984f8d80560cba6d2c4ef1b4938262548e089ca3129c7284e8383623a0a102c227040904860908f8c9d97174c7654f07859a3992599c50316652a5e0188a96854b0b2c1524ef1880a3c1a4c2c1a71309108625084209c170c6c705471d83761c7237fc67d0dfd36362088ef0897712ec6c64f73830e0644064452d87ea3dca102c0710a5a08127ccc033021539262e98e489f2f142428586669db306ec34186bf039127fe0db8ed8893f127c4ff426d8b8a09b24ffc3d1028211da26fc4df09ae146a41cc04d067d20b60c7818902d50f7e009811f07bd20ae416882b07620ef44ff482b905a20ac1d788389f2b14c427c84e8905b0eec1dc83ad10593e4e25484a307c93e4628883409f1f01240ce4f8d83c20a027c5c1b5013e06727c4c80b121e0ed448b4f878482098a25fc4bf01460672765cecb024a100c2274f858e5e1c827c1c8b7132e03d44374f8185c63aa27bfc56709d13df632e8da285e719f4179466d8a8e19b42bc4f7b95920e1c1e14f798cae19743194f7781463dd60dc80c8826f04dc0d3815c913f0a2c144889e9ee700b47a646878b06095221cc675035a1a1c21c4a3581ae28d26d7c02d1b5e073a594c4611652132a7b8c2df0c6d3dbe1d689c49edb0fd42d44f6b9df2073a07dc02d01f511561f484549ed3010c0334f6782ce01aa7b2c0df02093d8e06c82569ec3367c5644f5f829a17e42574f5d8a6e085a7adc1b30cfa0c246eb83349eb300dc7abc5011b2d3d5629b855683eb19e40fa4f5388c229327a8c5911e9f037c1314f4d8b02226c6da4f4b835a19d46a78f49909a177a7a1c5830b553cbe25e845a9e4736f43a14dab9b560d5a07bc6a901ed3c76295846106a11a2634487048a3310041914437844e146221ac07d0a7e0d921c6c62f095d0e2e21b8435071a0e2c3a64aaf955e1c226b9c2ab05d528be0188a2e91430a0c14e489b9ae616aa421c84311422264247889a9143120c24488a08473026c11c49ed863227b26f8cd990611377e33c83bf1be637826cdc7430efe2b920b9c173098d36666f886f8968b03841f04b3b8652377a59bc5c30cee0a5c18488498dee1ddc2ef44c38966122c2d284c3109a176a421c84310922112599c40d06451b7606a858301f61b7412b41d7807a075a598c22d0e392ca626683cc96431d4c1dbc0730a560eda58bc2ab1c2d2c466d787528e4b16043bc46e18e4a1b82580c6c90ea52bae11481d095cf17b42394ae580e6022a571c14108f52b26039852b06a92b162f78634956f1b040e64aaf8d5203ea552c5d31d952a86039852b1b360d5254bc02900462d12366c7db065d1b0636686c0951f11a428b4a858d8e1c1c541c03109ee0cba53fc4f50b06073c12a8a79819a1afa52ac58f0b6d293606c8a4c94a313dc01881d0944f13dc0188a26949b161c1e64a4989fe16e2513ca2703a1152e296854a947b03f43528705065d28de27185b0946b11841e64a338d061a8a517ca27039928ae27c851a944f3c8c3634773845a073228cc52d0ee5132e039846106ad07a654d8a2f156e0bfc180850f03da00240f481ef03f207ec51a851909ee13d451381c90d8e132c5418a2b149a29fa513cab704363cbc55d821f14b9132e55b8a2f05fe0c040f4851909ea292427884f7099607ec51a81bb0a1e07b4009803b00121afc3638a55146628dc528868306de289c0398a3c94ab29347a38b008a330bfc55b830103d207ec5178a3503de14640e74a35805a29e45154519956e0bfc18081e903f207ec28c8a34947313ec20c8d969467035406b8f1d146528d67a28a348a332adc28c8ac9156e28bc51c86c714920bfc1808a790a1e07b40048ac5149b1a9c27e8d9714aa0fa459d8a8f081a04ac5268b2894ab0fa420c8401152e2cc40958a4d81ae03ea524c2ff060207a428781ed001207e457584fb15ca2b8c6cb841915cd28e651782ff156e0c040f481ef147229e40e78a2f14721b1c3838a4d05fe2adc18081e903f23d1457182ff156e0c040f481f914922b9a526cab70a3236dc1a38a84949313f417f8ab70602066428781ed001214643308d97148b1004520c45108b528e65178ab705fe0c0428781ed001207a40f781fb145600b40e786bf0d8e) (ReplayFast.packedGroup 6 0x13fc51b8556a0d707fc834c50f0a35419e286851aa0cb265c48882c113153f0e7e18ccca0b7416c6678d0307fa2fc2831c4d109b6155a830c065007e01141d34e8785ce155431d4e43894e18ea07fc6730772390a07cc1b31d0d000e07f800301f1147e286851ea0bf07e42914ea58cf2069c752505782aa05645f14e33864a38ca4fbc6790cde27da296c4f50a5933562a08cd49fff174c7ff43df8b960f7a3b9c4f10ee512962f684a49fb3174c7ec4eb385be3aca1c5c4b907151f5e1de87d68227045c0894fcf808a3f3a4e9c9d31fc938ce28884e89b0b06b47194d839b06415c6c2821f1749417627e851e998b385c1be4c9389261c0e3978702911f087c649408982aa03f400280888f1f33143c7888ea0b7416c5fa83f717c9416e1fd83f919a5416605080c28af315e482650579b0608846c250558af2397a59bc1ab166d15e671f8578a0a70fdc51346bb807a1aea828c1c50469413e68283fd17e51e463c884f509ee334a811c44708f53f0e67f83fd17dd331644783f507fa332a646c5810b552d665ac8cc9198a2d5a5accc8d198a0d145ac4c8d991a2d72662c3490696331278cccd7199a0d1c5af45218a121482737caa508b5166e1168e6e81d7166c0754e5b80e2087c78c46918d22072270ac4f1039d366627b8b6e9af300b46e34cd589de3122646c34719a932166538ca9068e2d4a605ce1519a12776616822d173921164ee8d79191a087461a4717908a1c5a4eecc85198208846124927924e21624e9c6791be51c6e33d8d991cc90c1638d8306834b0694182489f93a62232432c9271f862192423ca4508b91b8e14886e2907f20fc4234717a0461c5a41fc297107d221614582971109220e44f89dd052e220a600cc0b07e230024f2ce5b07722792826c67b061129fe06a8a7e8af319ec2bc478f8f1e2fb2743ce871ba53a460d9867d1d21412e1ad83a2a09338fc72f4b6f843e2dba35bc2b70d6e3892823c41708b9211681181ab034a2112822c45d07aa116a463c20705ba08d2423c8c70512211a378c9850de2391a4eec89f13b9410e1a38bbaa0831274319503f85c608ea81ec1c5046540ee16a823aa0731e3455241d9807a076281bc0ef0265399e2488e66a06b0b8c2aa8df6a0670b8c2aa84a71bed3d2633a8f4881d703ac1f2417381360eb433a8172860b17141458304867300f419c40b58cea01641dd8e8b02fe02d26eac65d0cae37526b1c3471ac540c624d83e708591f96070842687630ec43f24ff790420eec4e24f638b063d8a0b4c16d082e05a2420c65d0cbe3fda41fc841051620fa68dcd11068a346a817c3b9075e2242816c20d00fd050e0a38142a05709fc0fb8282a053117434250278b220982812c0a307450c1633b830480a3027c02849d98b8617144ec50238366069c0d68840a043383c342501f89f6400280ec4fd20011bfe288833c83c3062437f4015802a004400481e11b1e0142394c3c1066d032e0c480ca8e3308dc11d82db04311c5e44581a1119910ee0e28236872713e480043378cca197433186571f2e4004269857082e7170c19b83930e321c5c394873902e610ea024c049068114e629c8214a03701e40ce4d779aee130280cc4290862163c2d95017884e0384082500b8522402a80ac49b08e5401e0c490068ed30a5c3b4412f852e04ba809c78d04fd404624d8ee0a01f0a444ae500d8ebe1772805c66b034203d42d286e293a70a4414b89d2909b0a444264f499fe6170c7a44e858c5a16e2424c3ad066e131c38d8e848237026c1d6811a8ed3170c0d5867705a221243b4412f81ea06ac16884910ed21bdc37d86ab0d6604ba371c1170b8a1b8a804c8a50586242a7f5cfeb114d1ade0a3821484db09b435b40cb832e032a736c4a9018e03247b98e6d02d600cc76f5007832e0322426c1ad1fe6213433a808ca00b0f5c1ad8472876b06b41da50038a62155a0adc1c3038e09f2097c15b025d1476284851c93230a94165813513214006284851a9eff15ac7bf4e339c6604b27ffc125154a166c1414fed8b4e370a7a0c329064a1122493cf41124d0d361a6832b06fd268614d89a10c83076c08744658bce04e423245e19fda21522eec5e10c8217727fec5a50c1d3fee25084789fcf113c7f384489ff301dc10a4ff788f63ede0c784508b93026c08dc11b0b91271e14b8fb68b930cdc2e489c69d13085403b80c29c03045c3378e889bfb0eb44874647835a0ed42d286471bf912962528e008dc71b8c2ed4ff58556084a7f9c675098d3b2676480f29fe304941414fef917e03d44d84fed914a03d4488477b92a60a4449146ad916603d44be4131822e19cc09886ad0ef602324e3c9c707253fae24782d106693fa60d681f49fcf047c1f246e78cea06b43734fe58cf2131a260c679098127961d789e493a30ebc4e84fe38b8a0a442ef4fe1877207d27efc3b9122d3b2676489089fbb11741e8845a9fb710cc22d43398a0e0ce255bcab703ad3f6609282809ecf105c7b34fd78062073a79acf991b27004c031480f87720ef440740b58362131c6c980b483af141c0eb4e5383b60a726b0c7410de61304263847d02ea394a5b7c02916de3cd26aac02900022dbe34881cc82f32dbc6aa83471ac1056e0bc815a84db1b941364fd587fa289a7e9c45d08b60ffc2284143828619627e8c0f31306)))) (q (q (ReplayFast.packedGroup 6 0x3d04129880309f63dfa1aec46d04a612c41d58da3074e12fc19d880309f60c9c1ae4803896a12cc3f74359864e13fc1ac446d875611b43ba44bfa11a163c2c58199089911b63328253075612fc2c7865f1e82159c2b5846d09d1199627d8252897f197c221844d0736200a236c65d075611b40c7835b20460e8a236c00f0cca197c1f484b30756113c226839b1b2e1fcc1de87a313c612fc236837c93c7139c1f48253030e10842dc499189ba138419d88269077051400d48279efe0e841d38363032e4244274425384a62b42401c18f032e3df423d477586b6368a28fc191073a11ea221c44b0892065c32f83a687b70a443ba435d86ba13a2129c4b50966094c4de434587420e8c32f819708a1094e36a8a87068a12dc25983db08860ca428f825314321fd47c242538daa2a1c1d582530942246a129c44304a60fa4792451f896e12cc1d58da30742064421e84211431110e1ed86d5150e0d1425983ab08862104192851f1b462c2c0c887f50bda11ea28fca870cba11ec1d586d507b6110c4208a09068a12cc40183bd094220ec3fa851e90072a1c36a83db0756282425984a11441110e1d58a09096e12cc2508a1887b712dc25989b7150e0f6c1d583450daa12cc420832508861f3c5854443868a094c36a83ab150e2cd423e83db093a210419284430cba2b8c413847b09660ef440187cf0a3f05140a48187064a312c32c851e904f19740bb84b30fe6278c46e8f7f13222272401c65d02ee12cc3d18803104e3dfc3fd89918b3a03d44c843db87560d1454386d509660ca46ad843d07b60e848128f7f0f460ef43f94d5b896e12cc4db4b35896e12cc504891b087a26da48dc3a10746197448d4a0988e611d432e89a893bf143422846d5897212cc4d2449d82961b52129ca87097212dc259825313be28244fd89f914020f4424e8ae6941312dc2598b3507560d1454389df04a612cc22e8fdd1412368c1d08191064a11d4585849d0fe928264ef8fdd08ba2a1c32e901493bf2a1c1a284b9096a12c425983ab13fa277c6d186570cba199483d4253896a12cc12989bc93bf12cc25a84b913fa1fa60518837077a286a129c4b9096626941d58345150e356c25982531b460e840c88325087a2c2c23a878389361f9a129ca871ab6197412983d12029094e32e865f07560d145438d5b0c96191425987e70fd228247bf83bd07b620bc2398ae308f6167423e88d7030e052c12989df054a0b2c3748c4b0f060c8c308854106fd3e161ed8f7e9ab712dc2598b35940a12dc25983ab150e12e44fd8345166a368c1d080ab1e092cd625b84b30fd612e44fd84b5142a1fb432e8f7f07ae40524c8c25313212c2e1d08da3087a0cec0c885f108f5210642083a08be317c42f984e8960f418c5154ab581460e9a556c4b5096626f2553c4b5096e12cc50a4a91897212dc259835b13f52a3e800851b0a1a0e9a543c4b3150e12d44de4a8d897212d425989fc950f12e4259835b1349292e28585cb09d1291e01b840f1b2d28ee1fb8b348d3300cc34c4a3182aa1c4c516c73109290d6629a84e880eb12e425a80750a5e0d62164c4b7096627844a482c914310d1627e83448b0f427c2c38446944b08ac6ad4345868a2b6a28bc4b9096a427226bc40b0a2d111e25a84b315590f1e25a84b70b020f1a1a2c345158d0ede25a84b70b020fb41db8f85078d0ede25a84b30c060fb4249434589b2135c26a84eb09a212c41a58345156a0edc5258b0b144a2ac47d58045006229445958447145a0cbc6db83e907ee2a4428b8b3500660384236801b014e06740b28e30945b011426c84d70e021c246cf86c9213e2c645168a91006603841af801a945b2cc453943b789aa134425a84b3076e28c451d803114a2291c778843d145a0d0c1fe8db700261c14711873107fe2ab45274a51896a12dc52843b7896a12dc5468aa700620edc5838a5187e216048508742876f00c426a84eb14ce08b45288a27076e0fa41fb83fd16062c345478a86955b180c2494a8d89a23ca421e90a5155a2a34853c3e908b92a3601884d11e5210f402287430e121b245378773166207bc7108a8ca14b13ac25a84b707e216041e387230e0a0cbc70590a38062296255ac4f909d6134425a84b7161e2ad45298b391e5200c421e8b2f07e2160419790a18fb60f1a84fc4b9096a14ac1a8509d80e60d4a84dc1550929426625a84b701ae0f22396c3530b0f367c39642558b0e0952743c4ad1d0d425e33f8312a12b14ac1ab426d8cf20bda068c0d301a203541364b41968207b2849c80500b2212a02ec05d00b61fe2848c5cf089d0296052824a9df713d477d45978b4a03ca2c9c5970b26199a847c5cb0cce165c22840a5814a085a846c58d0b16199a845c1f911e942260d182d3010a0572802c5f12009421e2f782bca10b0b3c6c44d598202040c6ac5083861205fc37b86ab1d3939660d78e589a5b34b469983f11a2142065728da91591396672c80ba9d3b06a474e4e638cf2398a2ecc673077e398c39e873f0eee1d842ec907f8c9a15ea731c1b11cc5374e14b8dd2888f111c0268342898b13cc2628583113541f628a8666a0f73e5c28d4d63a0d6148a5b8cd571ac62dc283cc34719a541de3ee824f0ade1bfa83ac1af20a940368069070a0e706bc6c450718ce615ea837c4fb0a3641b626e8f0a946f) (q (ReplayFast.packedGroup 6 0xb470a50258bda41021acc1b306b130460188c109ff717b47fd4175805205d22cac4f30b2912c60d984b0964f06bc82649f78cfa27da545c00f15152b360078acc95ef003c57b4a43801e290a592c00f16492ae60078ab895bf003c56f4aab801e2aaa535c00f14d52c8e0078b269627003c5894b1f801e2c7a582c00f160907060078b228113009c04441138382044a72dc0291cb520fe181883e89870eec2614eab85223aaa3e1c38509460d92292c6630f92080c3dc4345a07a1ee43e18344827304e429250238146368a74dcb8f043a2dea3e1c7c3204637a40e381c520460adc3e487cb05823a6a3e1c7c32046155482887c38f72071c0e29023056e1f0c1a243078df61bcc183502389b2139481e85570f7207144224e9ba07a1ee22bac5751d353a8e0db8ea28f871ee43e482c70f59198e3e185998b32197433186570602136483d501ba10e0ba280ac48f044936862f28da0976f15046c1488f911e2eda1a2c1c51d790af613e827b0caa0d120a5c14b0579302643c854710f910262838408890f121c248848d143d10862108c0897f30b2c4d145f5976e34fc0aa8bf8857b071c0e285f5057940464da82d111712d7e0958b5e9be319ec6f84169836a05a208dc565023503e633e80f8a00b141c06b84089fe7197431b4d4f8cde353a1dac5c507693fc632d8636876b0a441da43db8ce60f6a7f7c297035641327ebc65f08a138d60d68e34895712ac2174fad8ac23a927c8c67f1f69320e0da90588443320c611822119651fb60d887ec9f0b0a640794f7d9906308c10f8b929ed7158407f48498aca2122443c2cb110d3da611d823705aa0862645c67b0af52eee645821f174106560ca866696572cac5dd4f4189ee3f5a79dc6cb03b13b5e6de8ac89d2706ec01480731d2539960dd84f10a563b5c0e84a2f89ee28ba4c9ce6513253ca62118382982313dc0e641d98a0e07624eac9d51aae30441f98d708c6b196c31a4e8185c63a0218ac1b705ca0c52775c55f03e9158e2b189849d2b0b2c7754e678d3a1cfc7314d6f9ade354c1f88d748c7b02b431e4e6585a23c224c9c9931e1138ce36c8f91049d38b60d681b3111937de16d8e2c9be719547da4ded828e40b2602cd4b1ada0ff46024db38a7a0ac410c4533808a019a298c5310a66199a575caeb062d365e27f8f1e9ad3154c2a784e89ab73fbc43c4d2788d212ba625c4d31e752f2e4c188790512267a59ac2e11c252b1633f8ac496572f2c1f88bd68f17382c015878a9643129c2184ae18a6e2b82585c2311d6d2bae0c5824e95c740c42184ae19eba084c03b824e95a302841274aad834e120c17b4a8183623fca2bacded0ae90a3e1478c3504522e9253cc5d31fe103ae23480ea94130e5402749e389ba270626a851a93670e541a049a988d20f92161c2c31cc92646144857882bb04d4165815c8d0f40e46df468383fa349a2cac3f71f19075606681bd0b0603543a3868303aa1a1a25ec4bd0b29249e1e8901092370fa4035905a90cb05141ec84748df3036c085417589ea2baa05ec1fb0726093a05bc0b702ea02f237bc6730dee1be43bb87610c1741fc2ef45a38b46151430548418bde37da41dc2e3212d209e3a08fe48ff70efc6d947f1842201dc80d47ef8ac219e473183bf1be51fb633c8e63077e3a523c1c4f10f05095606c82548fd7036453c82548fd3138426c851a8fcf22241d7888c8a3f147c4934783805208b459046bb9ada0fc46b4466589b6134c28d45c99f5a1b1a2dcc017001604122b3c2311e29147e1818864896306ac0d787fa888715942e44421a0ae2dd40ab8b94881306f435d43cd83f63da21cfc4f51ed632321bdc0d707ea0d8e2c083cc86bb051407643599cc6375c826434583120c620a4c1491075003e00786d4864b2bc457683f91501094e2f8835908f1003e33283ab001e2ab419282531382188424d85b8865307ec291432783720c42192caad04a6163c00786570ca60eac1ad83a10a3e368a007c2530756108400784d50b1a163c1928345155a147c8008da2864b12d4259835b1379003e1ae8253001e0c9420a84b3135d0c9633283ab08420dec192800f06ba12c4259878306c50c961948327064a21021b1cf7f1322209c2f884e906c6368c0cd839f0ccd0dee007842106ba094c25a84b109660eac3f88a070fde102420a8443067619947bf84e906f6196c330907a86f711340cb81991b4614ec333400f955a10841ae825309660eac1ad8a0912360ca42c783d106761f9c2b389b30be617c400784ff06f5159e129856709f638ca210c42106ba12cc25b8a050fd61fb425a8a1504a60eac3f4900506b62824206837b09fe3dfc4d487748fd312d425984b7142a0d6c25a84b3096e28541d5850d12351dd62f884e906c611e2210c4b709660d7450284b5093628521aec35d1ab50e6e2868f2886bb0e6c1ae84b509661fa21cfc65b088a147a1cdc39b06ba0644210819b0962094c84683e9097d0e6e32f835d032e0e7c2288fdd089d0d7655683ab0eea0d7455689e3087a094c1d5839b141212846ff49e38756412a401c4d909ce16c235ac4910d6a399a007c5031b2e003c27444bf89f616c2236c56b06760e9a083c161020d0d7612984b5096e0eac236835d097e15fc2c8858f08860e6c58c8b2b15c203641e787210e22145c53944bf8cbe) (ReplayFast.packedGroup 6 0x3eac2848069015e201a18ecc3f1a522ebc69580b302aa180c3638733093102c618e8a39099e02c41aa8c22871301cc2958f1286ab32ac1aa837519590d560168cb11966180c7678dc681a301cc6dd40b1863a28e41e684cf1de63eac65480b1195502ce27a8f9c8163308c1c4800f07d213d401681cf0d7e1b1c36286cb1b3e1a9c34a874f0f0601cc1aa8cb118ee2b04266808902aa07642d480b1016603446d747838e3e0fa45da8bb308022ec42c08a34863b28e41e684cf1de63eac1bc840706e6104c18e8c7d1a2e30f45d687831a3931f66908d3117660e2456487150d923854620431d98fa347c5d78d191a560c7469247cb80e614ac27687ca9377348c5d78c3f1a5605544dd4dc19d9e32ca51cc035196a28e46574d239a520d9c69147e78246112a3dfc02915c9133e77984cf127a37022e4c29105161f9a267c5231ba602bc0fd81ef1f563bcc1b9837506ce133c2128bdd16ea2fcc5f48029045a17243b944cf899e2f745ba8bf317d208b43df44cf87d2106c20784ce9ba73bcc41583c31b832fac20d8cea9b57292c22844cf99ae31ec28384ce9b4f2e74616821f191134e66fe8916929b0ebc469493d927a0ebc7b7493d934e0ee44d2453b8a760d92494c3810bda0d9208dc94d127a241c4aa811b12511e962f88478863b0c7469c46a381ae055401387a50d4603f2267ccfd19e6338463d8cfb099e33fa3dfc0730f7d133e0de84ce8f2f03241c0809d1dbe0f641b247498f1a39a459d44cf89da14ac18f84610b021d2426787110e461e5a69cc58109da01cc013852b2009304e76f801b07ce2eee0a4836100fd202663d8cff1862335c5d08ce109ea2eec28ec31d007a3a4a032c4fd0a3a00d4404836707820ea40558064981b129c7794b6996d20d1c69c4c03860a261247dc56120e123e67e38dd71ba523de053809d07851fce0da87f290132ad4830480790120ee41d78807156a23da404c8fb10120eb455a88f89803142c28d47d385561e32025c4910fa5011e0258047033908e62c0823897fb30046018c0d07ee2ff2601c3eb07da300a600cc0118252e3e2f782d90c6d2db603c819c8f43067443d87e0839713c40e5404d8f420132288c7a10a212d063d090388a631e8429846f98f421be23f8c7a10fe12ca63d0908e96231e847c34ad38f4241ea2c9c7a10b252abe3d0908c950b1e845a049cb8f423e2a4dec7a11f2d09063d08240904f1e8475c47f38f423b0a074c7a101d11d6e3d0875a8fc71e846e045138f42144a3f0c7a11b4d036e3d080da8ccf1e84333419d8f4206723efc1b51cd91f4e3358ffc8f9f03d437140d381a6053c07e47cd8e62124a3e5c58120091dfe3bf8db68f930a440ec47bf8ea600a478b47b189520bc23d7c26704bd1eb600b82168f5700244e547a59b3e1c7c5944481804607cc1cf4137826e123c24088ba8f4736dc38080cd01aa160c7a684f31b6e1bd438282911e791e867978ad28f3f00a477d4799922a245c240891c8f2f425400283628ef313d47a1476d8b061de237acdb7005e2aba379ca851e81121624289bc8d6712044d645898b121942344c60316211a0e08c8e348b9706cc82a45258cde3a2a172c68316d908e606b83f30795052e27983f70c061a243a1411f8b96047c2254137917a12244de401f8f3208e400f8345038a1bcc3dc87df026e1f2c16c82e50a4a1eb40428b8e826f04dc33e87ce826f0c0c3dc8345057e41cc37d86f50d661ba43b687ad05d202140a587cd026e1f3a3b6c7b90cc60d1416f87c91d761db43e646f384721f7c2aa843a84731e643e987cf077e17e43cb81b1035e068c11c86f28f2f1e5c3e9479d810a3ab23cbc7cf0cc615843cac0ff01e51bce0d487aa8d3f17b47e643b194f20a7211cc7b10fe502e60d880b8840719e42bd401f8406007c1dd801f0762080e00f87a1075a1e8a00fc01f0fa61f3c33186790ac21fd4738401f803e1f4c3e783450cc61e843d287e10f3e0b9417182d90f2a1e5c3ce81a7040608e441386da8a870f44225401f8f321f3c0d887d30cc61f8400f80bb8ac207d200fc01f0cc6123c2b08dde803f151c3318561012e19e43d78e710a86151c0d887410d3e1bcc76d80bb0172007c72580731b551ebe1a287af0fc60b843df484f8df61fd63a08e628fc3213c3e747b1868a198c3fa87b105c20b5c3f087c0a07b1ac4844484f868a0afc74847e1909e1f82742c4ff1d093e3e27c8556809b01347c750398eb605aa818c1b5095240b643d816a9bcb01f429f82149a9f02ac00d48cb877e06c46f245cb889239242e58260918b014400d48af915e2314464844311951a1e343804f1fb1178e2f184810e961ce46a74793835201643c990709ad300dc070840f02151446288907c89bf137c6b44e1189be3842129c4df04a51dd626f87748be3137c2f84a4b89be292a0a4c4df0291356626f8d5890f7137c43d4e8d89be3a3212cc4df04b1050e26f8142822b137c08a401589be00527bfc4df1efd39b626f8e6c9f2b137c7ca4ee789be3b9a4b5c4df12d53b7e26f8ede849b137c1264ec189be3b022b6c4df0ad91d6e26f875a8f0b137c3c245eb89be17aa6c7c4df1b1d048e26f81228cb3137c32c401b89be006a274c4df09d138163a786a51c091f0e3e1837e832b064c0ca4131852204c2645c5611915264e18189929c2b))) (q (q (ReplayFast.packedGroup 6 0xdfa237c3fd07f6354a1a0c511068111862e885cd09d110ee6c28fc484972b84125442b8a6e13a2093c017024d0abe11e86630602085c09182af0339102630d86270ccd101e6df845a87b33f6422d43d78cb23b7c03f40fd913603f21e6c34502860aea1e4d04514810ebe1888313031637721c5cfa51f450e260e981e9048209e429884e886c71b641e1435d89f241a21aac12703390c8633f8aea863b0eec4ce426b81be006a134c6030c12330a0ebc81b0ff203d440041c98abe1c6a0a8c45b028b3f64707413781e6403c43440b190ae214c42d844310bd001e61b8d811a0900160028285079a13f40038151075e13f428d84e11de600d426780ef0a46054402f9031203a0f3456880070a16136c0a280b1000a0a141b380bf0e2e383c17f8fd904fa0a04746845b031e3b3403f8213056a3ee44de893b120a252c4a98669109100f64ee8cee807700ec363400789fa146c2858005050a3eac7798007064e0722003c4fd0a36075c002828505f6142c270901d028a148c0f780b1079a133c0778fab1de600d415f8269137a19a40a8805f15a240c413583ab06e60d9c05f80070802116c2398fd908a2063c091807f007a3f44079831d108604dc1488986863b0c74148895d13023eb4459431d90d2302443e88750ac215d2003c4fd0a363bcc01a82fb137a0c3c26e84db07d20c747fa85b31d9a001a18ec4fd0a36137418e84e109ba03a400d8c1300fe063c848431d81de13f42d9842a84d740741e6815115a20bec27e851b04d226f4187850b09c2136c0a280b11f563bcc01a80c90b923b7c7fc80cf04d6032404e8f7309c2136c1b683650f2e11da135c381083e20220a8c82b078613f428d850b1de63eac0a84269800a0a1427e851b0a163eac77986531f6a07261e181c883af001414282fb09b60514606867f1f6a26f41e18db912510516515850b028a0dd47d58ef3039320ac0a8c5c919d505160588005050a05147da81b9062228ac3139062828b13f40a284e10a3505161ba8ef30fbe0f347d584cf000a0dd41bc839315a2401c14284fd063a2204515909109320d5474c4129831a066c06440fb808216a2058c93d100e001414283cd099e03bc77984fd006a08dc11d843b01620db421a8c0100fa3a3409480fb0832100477085231e620514708865d0b3a15b20a2c14506ba376c0cb824c82530aac73e40fb900e08dc058843506da10ec1e684cf01de3bcc27e803501f6103428d8ee10a123cc41278e11032e0d7207dc0b109fa201c11b8c01086a3bcc0028285006a01f41e6843b1d1a3ccc1b6823b099e03bc21583d708e20f642378851003626f43f1830f1c1d02c6403823b046e086c00283cd099e3bcc1f48fab006a101c29181ef007a2ccc20087d3000f22bc0038d6702aa00ec363876f1dd230e462d876d18b100ee01386a70d2a3e82003c027063e01cc0588c6b03921b1c34a87bf015e001c06a8d0a800f06ec01d8006816301cc0138155011e1a4c34a86a50d8e03f477480d5187500f6779840707d200f420c80fb0162009c35e8c6918ca314c6338155071102c65cd8bcf17a22f340588b7e81f73bcc203803d08320fa407d8b9b0252054435f876b1dd22e143928b8682a3118406b86cb0e3e0d8c7a98f9b171a2f0c5d4857f03b20aac3d7412986422f6c5c18bd917822e2c2c0802d0a0e399207dc0d706423bcc1f48035004e03ec0e486c70d4e1a5407e815519c601cc3df8ed9015e00ee01d806281f7009c07d8c5718b631640aa868881f7009c06b832100e61a8c6398c7118a2306c2c084ed0a56102201ecef301de10ac2cf83e9099600b40e486c70d4e075c19080d701fa03ec63d81551abe00f46b340fb805a072436386a701ae03ec09480fd0d7e1c7c6cf8b9b17a62f545df8a711b8e118478e81510c0217f41c583c883af00b40e486c30d1a1afc36581bb0d7a2e6c5e78bcd177a2e245368a6f063e371c278852b0a0e075c0ec86010bfa15243a3856104d209ac2c446bd805a072436386950d4e3e840aa8cf48997318c5c08c19189e1d8c35e84c909951d8e26684cb913e3154635871509951af628381bd0d7a31542958c6c8d7b0c8444f86bc880f0fa420f840706e6104c5e380271ada1d8c62a8c61182e313462e831f0f951d8e67480d7004e1c7427a87630b021afc3628e050f3e1b2c6ae87c91901227e01386a90d2e1b247d081c9113d22be5eb8bc517a62f540588b80913f0554635468989da1a22442c31d0082018a403c21b0a4624f40f784cf1f560dbc1bc8375100e220677984fd0a36142c2e44807978e35ac6b28c5f004e055403987839e4207222e4c0350802116c2288fcf0b53401c031403d80e600f476c449988b612645e381551ad5126641f88ae875f401c18e8e0e86ab17241aa8885113d0d564e88297075e220218ecc01050102c63018d78800b0014034c1fd0a450016002806783de148a002c0b106de0db42678a3900ce3bcc1b3834f1b820fa469c8069187e2ebc4dd814d005a02cc0028f2080d334e448b88a51a52120c18e406780ce02c41b6836f06ce28e42cf84cf01de3eac77984fd087608dc03e8435180201a4803865907b2290421540699de602c41b383e9099e28e41b6836f046e10d422f882b0639019e77983e9099e28e4058836706da0dbc033801120ba136c1b2845f063a) (ReplayFast.packedGroup 6 0x10747854b6b96d60d1c69d4b6d891a3d6a4a3c07716d9229e4808941114e24dc6018946863b0c7440c4cd980b206c46f18fc48a7b0ad429e4cc39bca0e0a660ccc31982180c65f4b6196c233641a38cce99c717147a5483f907e22da52ec19714b933562f782e8995703cc4ce829710ed1fde0d881a70fed32a62d685af09d111363cf84e91496113264cc8e911de228c37888e296d32da469a496b820225aa64bc4fd1ded14f629e85f6867b013c19e4c8781c60982062c377018931f62128f2898ef14341d44b5f995e2d7c5f74c759ac21d92639c8611daa218a41cc9bd09d114562308280867b3f6419e88390a2a0a0259dc56f015a0942216c42d0862126c59d4c7188c209f247ac4fd11e92d365b18b4d045a2d0a636c0a11ff131ae42a8f8511bd31a60718262820f105c08343a19efe0e82633d011132d2f5e2718bd698cb1f0c2384c619bda006a62ec3b31dd522c62b0855f1161316e30f86130d112ff62f690328fcf03a43f34b8385fe038c739466389a238ba071c0e3170518063008bfd07f6198a62cc87d107a1bc44364c578756014c62ac9171d922152629c2e102dd31460b788a48aaf13fc29886130aad313e10d83e916213136813859105fb039c07182fd04bd312e6c182ab051d30fe2cb891c987b1fe443b83bf10f130ee2aa823704760b747984abb8cfe2aea606c2e11d45227640288eb077e23a2449c21b18190eb68178893075a22721f0c46907c1009e013802f00562dd260dc1b51bed27764ee884b11ca0a5c0794c0785b62dfa299c2d3059a268a032c53300c928864db8262901b306c40646438c8628823b5c76b185d1a2617f8688979334fc5e48153180d2f4e5e98153181d30e671189d48f470ff43d14bcf80622f3a614c66715a236ca09fc13f10fd30965f583fb19e130764a08feb128d306e4a083bf1285306676f8f74982f197c32e859d1efd11c61c2885f08e108ae1158cbc981b37946c14c018a7e0e0a5ffc6811ba12fe6265868097bf0fac6b8494d8a020c8a46ac8d5129a23725edccff199a0fdc67d4bd99136102444f4bd789aa155a5eac1591acd2f467bf83a68adb15b41274027972e009c5f24bcf80562dea5e6cc29182a3cec3804bc5986e2dec39b8c20978711845c44bc19936396c5e3422998622e841148cbc94730fa451c47cf83421f3a4c8c1ab13210b06160900881a7009c06944c587fa1312126c59904991e162cc8784901319cc404406580ca00125dfc11d1ced2e3e33f8b8e83d3074c0f446b583421ad25dec6731da526462b08990976b3e1447545a38ce6168a12cc1c704b1087e5ee8bdf043e2dd2482c90519792ec66138cd1045a2e5a5d7cbdd17e608b45ba4bad9aa6355c1fd8bfe90bf0dfc1b2849b070909ee3798d4a82b709fc0ad8d8e8387217c0e1827a975308dc4db82188cc70fbc3318d50936f08dc155823a8ed303cc45e89b7139221dc3b4899c971b116c8228aa4971709ec14081c708c12e260ad8e8c889b164c2264883910626725c3ca4b108d2e1616e82189707039c0ce4b8195ca1d5c3874b7f813a08620d2c99d130203cc0d288bc87bf09741ef825e96a3050c43f425b97f22622106c345041a0ae412d8658968f048c22648f380c2196409180e908a121fe03c82188c0323cc300887f17f92cce06080bf033912f625e866695832474560890c9653245c0798fb310a92c466668a2718612bae22d845d080a2a9219ac2ad162104be3238335025d1fce17887f305d52b861788ca495af2abc7854295852a03ca560c2d111492aee2f6866692a703e44a94a9b8cba18e2542c0f9122d144e80d82f083d307a428949359206248c4a48443127104be4aa886112a6250409788a88c8f24bc4998859126a191c4964a71829211d2536cbfb1a8635045dc8d3d0d470fbc3514a5d831e01fc6c74a45916e0b3c4614a41858e22da51cc28d13a90b0616082cd116928d6093819c8f5f272c3d743558fc60d52510cb29212213a24eec0f305320a5443742fd85fa06724e8cb97184e087c64345b189a213742d8407b80f605241b2434986922d8a4ddca7908b5252e52e8ad7045a2a6a49dc2a107b124a622d8cbc8bab142c2ea490599fa08ae1158c30915f2d346148347184d087610e8c88913f3af474d82290446307244dc21b1e2a226a147c28f184a2e541168cc091372aec75f8a5c8f2f1e5c6654881984230bc3cb8c3690bf118413f41eb832e07ac127485b80f23f0242bc46105051bd61fe86f490a7174c14e4445888a199a428c7db03fd210e33985de901319d43358a20900f13cc27b8cd518e91f7e27d861715a516ce27d8aaf0b651f6e2878a848f972d1c8218bbe8f9313e451590630c4e186c56947af813a3b023cfc50d21211e5e7b186e18dc23c0a3b6cb51192e0d1c64c40eda08a03b23b5c7db04711d8e22e8a451fa60df238dc53d0e351c9627f8c4b0aad13962a8854d08c1136627284d90aad049e00881268e370ac410946cb86be368a0c6c18d0336030a35ec085117d1a9632d82ad05051a4e2898a8489971874265468988c2199a08fcdcf023d198e1fc8bfc8c032ff41fe88f2897b12f42e784e88ba321dc2e4c291130116a64c3829110f9162627182168aeb03cc43e8ed1130d141e70b838289c3164c267c0e91c45132e31486668933129c1c144719a4e)) (q (ReplayFast.packedGroup 6 0x1284720480780e64252160c2c1091a122c4554491900e312215bc2b70a650b064aa849111510ade15b82c095770d942718f4e950b18cc66a863a839322a44978951039224e2496c9411d2224b2522c0790566162463446ff9e0a3c62299c53315810b3616688bc84a31f741288b3b0dfd155e32d86530aad110e48789131212110c47e49919fbe24622f9cee11c2e085c2f9847291172a1448644b189622642414c4b1111606a4414488b89622644445428d802e0f545a3411f9c92047a08ec28d1c46047481547a183b61b62299c533148912f62a684bc84ef354422b829d04ee1142081c2f102c6040c6ac87a0946b067c0b5871693f70fdc1f58cf8938724b47de8940843f087c2a74965896612dc25c89fa90ff0dd400045b19322267223dc5b11e3e11ea154c13505511b0610c887f00ee28d2359c96501e5166667a83f11a05121647188ef058a23920ecc6c103b1041e35989c3090a272206ec0dd020d15b62cc856c85f70bec55d46718ce242124a5c2d91589226e44d894a84d7071c135442b838a10aa106c20d05750abe157821487af01841eb45e3896a178a3efc6230fbd0e260e383888f270ef43c9425389fe094a5f8cda31f111ace35989ae97ab3a5c5c78f54968b2d1426a8e268a2b297428a4bc986260c4432b8ee4972b063c0cb8d2a96fb2a5c8014a41849e092c0c88e24907f108441f478380521e0a4dfc8ff01f2240a4ccc87b02d9262604288bc92472474452848f122d247e081810100351f3e079891d10aa229448889090b2e1f3a2fac5f51791203e40789188d6f14dc35b8e96911f247c07c89228fef14dc74b8ff9190e1ada111c1ad0fed039e130825f01ce386a10ec223043a223a160c2c113122904486443990de10e44cc48f990aa245c47c890c9337076c7ec422396fa307c1118c4283b335240ec8c7e92ff25fc07945798af2258469d899c932306c440c4445881611124bfc961052e21a24b2c8b7052e20f209ecfa7133d01fe09e807e90eb26fc4cd897f10ea26444b2452d8a5a33a2351cb9517c632dc65f86a319752e366128cec96ef2fac6768cdf173a1a8c6744b6999e2181c6764a7f99fe2fbc6188a7f19452d9e0108a7e8beb2ddc2fa43f599ea2fc41fa8d02968b2d140a08d38950320ac675400180d20002450c4051cdd210e0b1815f0fc520c67d483628fcb00346c942ad84ea0ab433346cb9fee0ef41dc881e8c0330cc5178cce87cf33245178c2c84f709ec62f419b803634d4365418d87ce22fa028ccdd20f22d92000c55505fe2d64332800106d6066c0f0818d046213e484587e90a361374286850b00a218043b68ad318c211723b6c30d0d011806286852303de02bc5a787cb0cc62dc427a8b6f0ed9000627c908b0336199428d839306ee1374286850b06d606340f08051068a02bc10d800108ba116c6308451097a4114202868100723b7c6e54001969e1f2c5b480010d2a1b1c0ba8ea116e100063df8bd50001177e5b38d07068e34221f3c8ad116e20f44c888b28337066c1f342ff8a1a28aa0cdc19b09f2199428d839309ba143428582ff05f60b8c16a830d06ee199c1b585f71e320cd622d8fdd1a3d0bfe14e86650aaa13e428d850d03360e4c845801f1e320bfc340845b171a1a2419a8a788a9f2f745138be48337066c1f3c4f90a3614345ac42b5884e1f941f3419b8a460dac2a7855507860ddc1d584f90a820a140fc86d90466066c14d851b07261374286850b0cc60ea40c8818b032e01dc5b98317043219a432982b91b9e361c228842f0c0220c42ef8d41150226ba0cdc23307860dac2a7855503f21b6427c851b07261a04286850b0752065c0cd80770cce086415a88a08217042c0b7433f8b8a210a054d077015202b419f4d5792d62ef26a9c79f14552ef62548c5293b30b846a982328bbf1cf43bb8bbd13b2177a6a9c9ff036e12a432b8b73049e34fa630c45b08a23f7482284050bee00e476f8c609aa3115c7ff829c9a9f13e4331851a96ef055c0ac8b769a9b184c30f8ad28fcb1f942184d419002263440f4bdf916620f437388bc96132c245ef498d834e131a2edc97910da1b9c4c645938cea176a222c593088934fe0b68e1910fd34f66658cd307da333a085c10b01ba05b269dc0bb133d25ae081896a82c3058408641f5884207d269cce27168a13743d24a23932e3ef44d743b18762115a4c9c377018d037e2b8810b1b1e037c14148438aee1d7e3af884284b7264c12d8f0883eb03e446788b103e92026404866f0cf2288a0f4c1e90ccd34d60538d4e952f195c7f941d1952e13d40e88ef90ef115e607c89c50af2259a637c6551fe1318e63183f118dd05860b28161033915c60058f0e83d307a42b8444589ae11ac2228d1c9a5701fc0914d2981e6349e439899711f226ba31bc5eb0c6d34964ce898112ce21dc4c889c49a47363c1414d1f9f6e11d268ec5931c4d20be4178d6e8d671acc4da4bdf935e22e42478555136920be5ef83f7105d2f7e5ef8d56938711fc24589c292e719544b94d1990da21f4162886e96132c24246848b0aaa230a584c8bd092215544e445798ac215e2507c14108e9282e1b58b0892e7196c32f84bc906325cc4188a0f0fde282a46bce3f0aed0bf617e8260905f0fb46a645f191ae0214417447b8be211ea68bc16707c51e760d8879c9a17) (ReplayFast.packedGroup 6 0x148c02f8061029211e423a8653099e3ed40a240e9810e15541b583770a4602fc05e84f90a820f0400280c107561fa433281fb00be01840fe81510a2a065419a80e913b20c6409b8fd10cd215842b987650e8203cc26b883d131a21da26bcfe90b910cd63f489e30a862e546a941959776219400d41518aaa0ddc29180bf017a13e41e080050182199403081fd046234fc19384d701d3021c29181fb03fa0542043c555043628ac285836b06ee148c05f80bd09f20f047d5800501821fa44f1866503fa07bc07482311a7e0c9c340819507d20cd4346845b010e2a7c56988f31bda17da043ca2f010d0cd61f483350d1b34445178c4089af2b3c3f09018832b1174524806b0331021e0578d131a1a343c5d5807302b2021a074c21b1456142c1b5837707823eac00280c1017e1fa4291806103fa07bc0c98195031e2e541eb845b01d2344462084d7145d065629187e907823eac1b58a2b0a16064c2aa821b0726001406080bf13c6199402f806103fa07bc0578b33029221ec0a185f7032a1a0434687e1033211741f48c23145e345451784f5191e2dbc5d541999a6634446208fd517ed064e0c98199159e0f241eb468d9f0238da335cca7184632c465a83f7145d021e0148691010d150e71b82b48a77334c5178c3689af35fc69744618cae2a6a190c2e30641113628689b2888701a46668c3100ce304451786c307d23c64346850d20de2f6c1f4906f19fe0fc467980e1145633f44f189a919c2165c6d241cd80520732141c4ad02dd087e10f89d103b31bcc5e28c3283930cec227412f83c2030c05087f08207413c66840b1895a18ea01cc0c70072278c33280b110fe0ddc1b583750f9228ac7c78fa51ff63b8c2868ea900d60a744508e49056902c633289e30fd20f041d5803901de07bc14280af0506040c7d281e1016205347cf866b13963fe464b845d1c3e360c248812f1dc6128c25684d7089607244a0885d127e202434141c995823554595412f88ba0afc0b3812f1bd22474488859716e104be142829d13863924713882e816300e414181030cca0f040f782850b7201ac3d582151c3e360c0588e43088601ac057829d0a6622845dc8c951a8a351c62284ed16dd02c601c86650506040c2dc82151b060f043d58e1f00d607847d283370fd20eac0fc80ef03de0a140ec829b061a0724058844d0896150c27e840b1d5d02c60588935124238d433a812e83930f043d58e1f00d616e46e48f1b039214ea0ecc06b07d20a74289826711423d9401b81d88207278c3f483c103f20284568856d1f3e195c32e806b0f56394470f81e11b9a040c14e8533114232f2141c66513c60f040fc81ef047608dc34f84610b720a0c7b4829c88c3301c7cf428384ce078410d86650fd216e403587ab17520fa470f82831142118427e81d982f21f2c5a78773145e076234fc0a11b9a320c56882070ada01ac32b865d1ca20bb217ec2fd10ee06ac4ce466b83c23e940da87af1f3d14ee29d82ee8c8f105c20d83828c670b8411d438b8ac2403201cc03903f20a143198541018e0e2c1d583c110fe0ddc33283931f1e2b44754871703eb10840fa88cd11ba22c46f84633807208ec063838b051e0f0407988a5122e215448c890f0342157c07f4443853603cc48b88551212248c67143d587aa2de45e943d597f62ee40aa8d42825f19e44ab4039850a191c01c81b905360c3409782d9018e07846e680c307560f043e487e90cca1fc404e809f066e1a7c6c18e1f06ca110c1f1838309fa211c1ea412f8c8e1f2401c829b0372191c14280c71f4a07846e680c307560f04332809d013e3fe470f8d83025e110e23e8632825f0a6c6c183370cca1fa41868d9105de0724097843109fa0f562268442839319943f4845b08ba249c1b2838309fa2e1a097c0f30f9e19ac48e40398c8e1f2432382bf050a031c0f083ab025e1a9401c8ecd16421e5a01cc647018e3e940f0812f0d4a00e43f483c107560afc0fc828508ba0f5425384991b223de451a807d15a2360c43181c90f4a3dac4df46a587560afc14284fd06e6146c1f1850d108e3b347df412f818e0eac0f08fa50c8e0afc0fc82850ed21a94766812f0f621e5e7e189c2825f3644218812e8d4b11743d886a48edb22043798c9f0f2e334a352c76d0d491da63b681f906e61a966c886a487ab117422d84a7085e0f5421e88c48c8f031c43f82370c8e372c6e682d50cca2dfa323c0c710fe07e4142829d03c2031c1d586650ed2191c16e826713c608dc59f81ef12a6086400b8a2114f2116c53f495383c2031c1d586650ed2191c4f18237057e0284568824d0cbe195c32e901d050639443e9845d13aa288a323c71705da26dc53c82830b7a191a3b4cf9f19060274562464781e63ec43b442cd8c9a3ec2160c2cd133904be097864705823072499c501000112f6313861b09790bf60d681b310dd09c613882fc91f309cc522819c911f23e4079475f937e223c43185610f4a41c42e2875e8f4b254c4994607917a03d443b46059ff6418c3d244e188ae13844ea42698c0e09a4682453d9a0218146814241848214f4333463381e6245c4848ce310a914ee25384990d3e14ec31946a5853a0ba417886a50c65218e431895112ae271c4984ac598363982560cc63188d25567ba809d1ed1166e278859b0ee522ae0d980ba9153))))) (q (q (q (ReplayFast.packedGroup 6 0x5c60c808703fa3eac03d845d01ca33aa03dcfab00f2148c03087e90092005c60c808703fa07bc1f4807b01ca09ea03dc3e91f56012403c8129200e148c03087e9002e3064043866503f607f40f7845b1fb201ec27c809114963f743b18435019e086c05e40cf8f92227c08e407b88b63f641f4837f00fa08dc6c1811c809301e404387e90cca148c02f80610036012422e845b0246037c03d80a310bd01ee3f4852300c2017c00d8079010e012422d812301be1174332885f0fd2148c030805f003601e4043804908b6048c06f81fb03fa3f6403d86d90dbe11741f481ef1eea360c05ece0f01d1021e00284fd01462a3a024c07b0a46018402f807913c607ec0fe81ef017a3b3402480a11c660512024cecd0cca02bc10a8151019e021c28f8f910091021e5c48df31f750126057821502a23b34803851f02923dd40dc83191eee012432a87c308e2114404340cf815e199410a81511d9a401c3f484d10a1a14243cf8bc3156a147c0a487c31f22021e08d80af010e2c446398e9911aa0ee48058924817b2b3c3f4866509f21f245e183270452147c657407b80f204a47b9852300c203ec3f4805f003619940fd81fd00f62efc05e8207019e08ec4aa8ba905ba0ac43408e0f15a61a1427e80ed208e0e12067c07b0fd2148c030805f003602f4103807901f6086c067866503f607f451583931616155406f850b0a1a2ad4193845b000a1a046e8836501ca352c62f8bc7190235746b284f70a3903961d68e9913ca0a5c68d40bd8a4607f40fd8bbf00f2018407d8053046e08cc515839301be0b542868ab508b6383c49e82e480f701e4291806101f61fa402f801b0cca07bc057807b017a086411b8a2b0726143455a80df08b624f404340df94560244822879e817b01e4332852303f61b64050800506ca02f41bf407b8a46018403c80fb0fd2017c00d866503f601ec1ee8091046e08640508ad11c663f5a048c7e90cca13e45158a4b13bd01ee03c86650a4607bc057845b073601ec10c823707262ad4002893d1a96317c5e38d991935021e5e08c5e80f701e44f186650a4607ec0fe81ef0db20284568856d1bd638ec00280bd203e1a1408788a918ca220c5e583b91a961aec13d40798fd2199429181fb00be01840fe80bf01820f0404380df046e01e41b4807b00fa10d47998b330036048c6c780e508b604dc77086c080f3148c04380df046e08ec1e08005018202fc1d587e913c619940fd805f00c207f41c1809108b62b3c0b98017041201e41aa8337032606540b385b8832b3ed45108c7109f62b8c07984e11a4d064e32a8a2104f905ce22d8acf046e1fa44f1866500362e0c2ea8137066e3da45fc8c28826f278c568856d0cae04da048c523010e037c11b83c11f56030405f87e90cca07ec02f80610122006c09181730792197c3308ad116a22cca0b9cacf0fcd024629181fb03fa3f641e08005010e0e0c06f8237040208ec7d580bf075601840298017041237b403c8337012211745678b3302223cfc22e8acf13c6086c3f48665032611242658fe71f2616d423581990cce03cc0b986690ba22134356843a8327195452581379f6a4082048c0170a4607ec0fe8fd913c602fc06f8ded04ca0f040438237041200141c1823b04361264254849b189e0fa421980c10756148c0f7809107fe2a3417683190cd204da0b9cc5910ed04de074853b026e3f44079876d05f215842d485d71b41037e04383c1000a030405f86650a4607ec03081fd03de037c22e845b07d210cc0b98d8311360a3c5d8885b055e01f45e78b330706191c2208091175e124400386f30ed60cba0b9c45b1fb2315a0a4c77b10c104760f7851f01d3329c5178c2281bf021c1e08fab000a02fc4f1852303f6037c766814481bf021c7668149078200141d587e913c6199429181fb03fa014c07484fb0d0a037c7fa81951f75037e06080bf0756148c02f806100a63eec18c865502e60fa40298c5501be3f6408e89d482e70c6432a8f9107820eac62a8fd9057a2e0c1408c1304c6297416b834f06d2109c45340e987820cdc0a482bf159e021c00280c1017e0eac3f489e30a4607ec02f806103fa07bc057851b0a1605cc2fc8f9109961f7c07483830a3e37947ec8b831826109c417892c82e7148c0fe81fb078200140438acf0292064c1d5866500a605cc7fa8195857a31520b9c0c10a4607f4030805f03f60f0400280bf0756014c62a83c10fd2278c3328fd917062f0c28a8c1317760da42a185b5105e24dc49f8901128a250c4a0855f02e5064e0f780af0d022b4c38d8fbb02a334c46208d11176632442778b6e8293021c29181fd051e0c9c7dd8cae828b07bc11e856d09d6333463d8c3119ae2f3c55b40e99a6231046888bb309de166c5b7852b192237946904087818202fc4f186650a4607ec0fe80bd010e3e3c7c880e91e2a1f240a28caf04523eea0a2cf1508b63f643fb40e98a4607f433280871f1e3e44515850b06d60ddc05f80bd072613e41e08fab01820eac3f481fb00be018428a819317b21f2428f8999195e116c5ca875f08a2373c15b40879456142c1b583770a4602fc05e84f90a820f047d5800501820eac3f489e30cca07ec03081fd0aaa021c074845d14922b3c0a28fe7099e20bc0a4851510e604dc7e8856109ae03ca0a4c231064e34a20a2c0c1017e) (q (ReplayFast.packedGroup 6 0x296052856c8573068447642ab81fe0ee416642a3853620ea149c28f08423142146c911122e123423f88a509762452143cf610d7d06ee1fb8bf4811300dc7b240559b0633bc5ce8c2d191200a4278829280072e745f58ced09ea000c3848f8d19920224677836f16ee01542008cea8113180c1434055985a2fac2cf85011eae0de41918b9d06de002c0068ced171a2d7466f8b7702aa01cc001871500aa13342bf835708be0f9202ac771063e13d42cf802d037616ac5b48cb90112149c2978c890462085c15182ab1942035436e8daf00aa28ca044c71506ae117c4f183e48007055435486970d920224001805701650a1e27a859f0ea639ec36284cd0a561d3c2d58cdf06da2e32137cf451e1a2b0a12cc5c50b25095e15b892c83ab012403141859a6a0e8a0a7c40d14a901be1fe802f0636160c06a82591c161bd427b85ff0bf61c0438281a1029e03343a78f4d04ae3bd408b8e470b8a1bb437786eb0dca0614328826f00de14a40ea425b975a11bc1fc8d7484b313b42d58e2b1c1509461f48f250f1d090627485eb0a6218e210cc4ef0e1d04760d5811c841f02b4128420d801a0a32104c2d9108107262e781c883eb12c441441eb809222120e2cbd91b05070e27f8c5a831b062c7048d3482e7128c6064169847601ec119413f89fa00141b3853c8277084c10b81eb128d044601b840f1c6102462a88ad280f7012403d813b0a6e31b40488dcb1e2a071406181890fe6154430d862702220854063801107820dd41a086430dfd024604881118222148a048c13b0a6e085400b8c6d027e024435b89e304c104fe0488551027601ec2ea8537018606d4063837716fa04fc10a85b9045205ca09fc24f03b6148a048c091027701ec2ea8537046215542a98049018e3e940f083c106ea0ddc1b5887f1dc60c9c09d833d1c92070c3a48427105e01ac6338a6c827708c402480c710fe0c9c1bb8fa51dc60dac1d585530aaa1504835813b050e081c734818d1a4a21d42418cb08277096c1438ca480f7012409d811100f504ee1ae807b0a422b42088c3010baa00e409440918a6e3e3a03dc53701223e3c088852300f60124094c4f920d501ee048893300020dd42918e8f06de0714063805f0a3229c403d82310a2a401c09485410276196c329865d1b3a408c120893d205617d40c6413b92660004048853706ea031c291805f0a3201ec118851500a63a3c7b9836f050a071409d82b9041a096426f856b127a17d4461883d1166380445e413b838a086400b8c1904b61a8a048c5550092031c09d85d502223a5c5c785371ff2379478a807b075a06241d5845b08ba1c5c2a084f90f92024429e8405107e07d209dce970baa04445c78f150276417c01c893a8277278c27c842b0a1e0f62088c0491325036e525845a818b0124063407b80f615540628e1d1d2d03160da804920b101ee29b8541018a036c118807b10b6140408883771cb904460508f9f01420c046c8882701de06d40ce8111038a014c3f1875b1c42083c03e81ef1bd60eac09d83e9080a0bac50789a1027e03cc4e289810ba20cfa09fc8090a9610ec77f413b8602209c7cc40db818a06d429b80db1d8e12a422e40db81420c040da81c51f3e0824291865901b604ea062c1b50a6e012406289931a7d031609f8049036a14dc0e282311616159c7fc800b0022031437c902c827f14dc09f8169046201247fc8f9e8bab353c2aa8f1509d5172e050856c8b930fa461c459b84762e1411b456b8ad61b3a0fec16f03f9166666485898de630b22a5cccf0de630ca1c4cdbf07123f622a1c41d08b914f68008c770a3509a666082690a7914963f689ae8a3b30cc5d1822d1a01145620d806a89ef00bc51e44eb89fe3532270c3ff08b9135e4ba8a0d14221fb441942a180720a82268d01716410996079891704ca244a1d9c55f0766172a093c127128d133e2c08f6c899716847f644bf83a63f62047c7530d8e1a5435f8d9f005214ac03983571cf6023c22f8f5e893b25cc22444919ece0e0a23cc50d1e8d11c620c845c839f13d401181f3039d110628689c11de110ce0198d9487bb07dc29143c582aa07321d6c5371d110d5627d8415061212fa19bc87301e60a5c4cb431986320e3c74343358caa18d218cc2e705050c263108615155e20e2128c2510c790b9614e801505410b6e42d816a85af244440d8963135a04e64d8813913150af6381832e856f34f44fd8598855f3eec33541cd80523cac0e642939e221d5c2a5426590aa06b448c826507723d22132c919077224646358fbb10aa0a4448489a111fa158417c82850b8610cc0d6867509663f1c5948739078a1fbc40581b906223e4448e8eef0bc6242c48a82d7093a22941a78c0306b6243a0fec89f084222920cdc0f310aa246447e811b101506661f48e23105d065608a8522832700cc79a417382de0f54452415199622f845c98ca7193a1cdc65a41498dee2c9a0a2c66f0a4a04de0bf8e2881fb160c06a80fc82470a4c07c411d85260c2208dc0970ac21e4a087c1a900b219dc14b90831cb103ee16d8e6081db101478040e58cc63d1a06fcd8318961eb412e40cf84ba097c00b8588817b26444454087a092322a03dc2311ea901e61fe86f28093148c02f806113c61fa403c80870092005c03d819b06be3e541bf407b809201e429180610fd2) (ReplayFast.packedGroup 6 0x111a06ecf23213d0336021803b00ea2b6c1b48a7714ca29a4295909f1b3e1c043a88db714ae00ec5398a59007601d453b8adb144a3d9c531404394d600ee03a8adb01ba2c8c0218b25155608b40668a8b07f6055401d8b30819b180c2f08af71e360702021c0dd15b601d45918165163e07041ff8aab01d62bdc0668a8b01c2042458983e1087a2c143a986bf068e1c2c5218339018a39d40218ab8821312e424a40eb86da044458940cd82ca2c7c0e083ff09da12d425b832b1b6e0ff42f587010e0a11a4075870b019a1d3c5018adf087a3d3477a8b0502122252088c4b915921c54364869702ca2c7c014822d16623c9c0888a8a82cb059457b817516260edc1b68b2482eb12e424a8aaa82cb00ac52840dd95b60374276821902ca00ac528832f0bae1c14398844702ea2c541b48b2c82eb08640b28adb01ba13b42eb84b5096e12cc0ba83a306d22a242058b19140e2814251843d0866124a1d1c02b09da0cbc3828731088e1c243648753156505d656d80dd0432059401584ed065e1c243648b310e0a1cc4223817506d22aca0bac02b09da0cbc38486c91662175c55441658432037456d83a302ea0d9c1b9816501de11520b2c3a302ea0dcc1b38b1b078e2a24207816488ab2aa458d8a89088e173c59843c782ea0e8c10c80dd15b6115458a83c70e421cbc2238373163511561b381748213191419c8108886f12e4259896507a227e20bac3a315ea086406e8adb154605d457c83b70a6905d61b48afd0c06111c39a87310e661b243aa876f02ea10dc3bc8aed157e1f4c56e43a384322b6c06e84ed0c9e12e40bb81830c8a14ac56487151b3e1a5c364875107462a8c11687bf0ee61f5c2a443a386e612e456487130e62111c39183c7165a2acc25c8ac90e2a1b2434b8029045a2cc47938a9302230534088421981ba2b6c25c83a3214e086451d845515f9086685380dd04320dcc2ca836915e9165625c8aa3092b2b2458087148433193c25c817703061914015849506d22c64564908104321c543eb86c918222ac224ac22d15610ce625c84b70671124e51f83471605115655987530d7e367c56485aa87470fa456d83f707f6059606e8adb0c0613b456383670972325c53d8a89045a2a8206ec07515b6037457f816507d20dcc59e83fb192e2a521a9c073097212d4396849282cb01d406e8aff06ce2c7427e807300ea037457f8adb097212d41a987130e461cc41e38b2f148e2a5424983731679037603a8b3915b613cc03a80dd161e0594597843d07462c7422a85d6874710f41ca896482cb01d456d84f307e2175c1e38b1d0e460da43828595167903760158adb09e601d406e8b2f07e21b341e340dd80ea0d1c529804915b613cc24a8b3d07fe16cc1fe8a95086639d401980dd02ca0e8a2d9c4b50966175c50384691639125603a8adb096a12cc2ca83f70e0a1cc424a814d02aa10cc54a45ab86ce2c6a29ac36915f901d62f18075158d139e0248e7480eb16cc03a853515b613cc52f85d707d20fc41fb85f50b562cb407085f7161a3bc421e84dd09ce0d0c5a2810c8bef0d1c7cc8a4e8beb0ddc56645b380ea178c56d85b315f613cc51d85d714e517565418a588b670ddc0e0407580ea178c29a85b315b629a45898af5151217541bb8b1a8bab12d4259859507ee1c04382871f0e620f1c24a8b15029a17d45818347147e10cc2ea45f58bc20fdc2ca87010e3e0f1c58a85f916322f5c778407595b616cc29a85e300e9124e25a84b3213501d62f585fb0bea299453484f906ee36dc53a87010e0a367c39880750926296c2fc8f548beb17ec25a84b30bee2bd41bb8db7163617d438245fb87fa0fec1bb8afc8bef17dc27985d68bef12d425983770a2e28c457e45f582aa28b22f5ca6b16262bdc27983fd0bad178e29a8adb06ea14045358b130bc60de459245e3896a12cc28b87130e461cc42f18a8b07f6426a2f1cef7081e0fa41e38b1e8a6b16cc56d836b14d614d41b78af68a6b14d47c785f90bc20dc459245e1896a12cc2ca83f71925175e28b8dbd1f191756279802b065e1c046cf8517163116ce2d98ada8b9f1b2439a45b384362b3454e837706ea2b548298ac6894b12d425984a5140d124e25a84b3092516ae1fb83fd152508665648781043104b602c81a90d3604b22b5cbcb13a6220a258c04920b212c22b3c04d1c3d155e22e8cae8a9700e40ff43f5809200e429143ef8bc22fba1f6c3f507de2fb41f68bf4814b077c05243ef87ea0fbc1fd8cf884df167c31d413b84de04ea048c26f012109061378240824f09bc09342a184de0a82275c26f09d514c613788428a5f09bc4a3430984de0c221aac26f06a91276137849c897b09bc25e403984de00e2294c26f11f104be137812e8a4309bc42842ad84de0ab228cc26f1a390586137816083d309bc0f4444584de1112288c26f15ad13de1378c6881c709bc07144f184de155a204c26f0811137e13787de899b09bc2d944b184de1f6a237c26f0f910d061378340887709bc349404784de011a026c26f00990fe6137851087cb09bc5a043d984de2b4a1dcc26f13790eb61378826874709bc3f1435d84de1f8219fc26f0ccd0676137819c86470efc748431f891e069c4c28c7902b906ee1fc81ba8273258c09c881a8603087c0cd42cd81e6202c48c890907b621520d4c1a91c89))) (q (ReplayFast.packedGroup 6 0x247c25e851904ad03f61be80f51f1202ac1ce8e7516b103d66648cf119da0fdc1f340ef80ee3d72075c3bf0aed03863c6878e81bb30b45f5852d19e1033601680fc80eb12b403a81b500923e7c7d2809f013a05ac066891f192d033602481b500ea033418c82df025e03141ba8d830f7103667668264819b06d41a284ad019901d62568074819b2dcc0b681951f3d01d606283ab036a37a40248f9f014602845b982e705be04bc03a86270193186c1dc8a2a80eb0afc1c1834f1b0601d4481886112a224bc49c81ab060e397a03ace9111fe24c442c892b0cf20c147e2403b8706385c6c140318f8203e43de402f8192028c49e402b975a096c0dd8c0e801f01d456680cd005e00ec25c84b5096600c406c89fd11b6003c19683e9078220dc0428a8700560ddc1c684af0bf203740a98a8915422a5206ec4b915e62a84577402b950e12cc25a80d90062236c0178acd097227f4066800f078220dc042894f06560e0c2aa848715a9003e25a84b301b200c446d84b913fa01d456680cd005e193c0bb81830c8a281c1e08837143602143eb8a2f001e00ac0aa8a7a801f033406c84b5096600c446d802f159a12e44fe83c1106e02140bb81830c9e191450d87d7145e01d40078a7a80572b3425a84b3097203644fe8395019a0da425a84b3096e285401d8ecb13b62c341a38a4f00d2287444c829115d1003e25a84b30062036446d802f02a60554566803b0c961914015854106ee003c578875d0c5a1d643088a1e805712d4259803101b2236c017815302aa281c066832b0076167c32586450932003c50f8e390eb9003e25a84b30062036446d84b913fa2b3401780cd0056003c3278177030619141e08837143602143eb8573145e037455440d981b2128424d80e081b32b34066832b0076036410d80eb1cd60d6c1e08383003e13fc27886051bb211cc0c88f5d0b1e3dfc1d480ef01ea0f4451b40f58436192c0be84b7096627841648835142e083c153897681df13fc30f854d07f213a2075c0d9043600c4566802f097212cc469889101de0dac1b080eb044e03d421b85f3157903be25c84b301b200c4469889101de086c066832b0076167c325817d0c8a0e0c08484f10c5a11cc50086b5086d03d603a80f514f9036606c8acd097212cc1e089a481b300c456680cd065600ec25b84b307860d6c1c180d9114a252427880ef08e604242c783d11d09036656683c3019a0cac1ad83830aaa00ec08883e900ce0362088ca491b2e163423940d980ea03340178a2f01b229ea084c075019a0cac0178aef17c60c941a98af081df01d4017815302b22a4a075c075005e2a540aa8b3c80632b3401780cd005600ec0a686d50782007c07584ff06d60ddc07781410c0a086c0188aca81df00ec0758075159a0ddc0b7862d057e150436a83c10b3e003c327864b096a19142598a1b106e287c83a860d13e21e2462987610cda253a075c03b01d612b425485b481d703341958a87070503862da803a80eb03bc08880eb019a0cac01d858f0212389c36a8acd0782007c035858f094605041c184ff01c2094c6bd833b00e9044607580ef02120334195803b02222b9c23983830b1a2922088c0ef094200ec2da810981de03ac56680cd065600ec007864f096e12cc2118411083a39a4573847308ea283c32d8653030e063c753896511b228644f083c118fa0b2c41a8a170a8213c483a800113d903be25a84b3113212e44fe80ef159a003c0bb818103060f04096883681d71b540848acd007612d4259839501d60d6c6c68aa513b503ae01d80eb06b63632075cacd072a03ac08480ef0222059422e41118076167c25a81770c8a12cc224844b0cb6063c23b811082cb03ac0778acd0076167c25a81770c8a12cc208841d021236c436a83950892112c32d818f08ee276c088ca1d0dc62262084ca91154d03ae1b48acc81c310442c78e8481b32acc1a98aa8819b2b1c066836715990336563802f15962b3401d8373071e0dd456c803b097212d42598ac902121c4c53d8ab30e6205541a9849707d217e42da40758eea136c0e48dab0087100c22e40318a2e36a4793402f807600bc52b8031071e2992018ca73007600bc52b841d0b6a17e403a8a59096a12cc0188a8300861c143e68a7480eb033453b80e114d600ec25a84b70afe163c2c88a6f14c20fac06c8a75079e0da4390807514d103860178a571a1600ea066c02f14ae00ec27f80cd01c218ac309862d0c3e29d41a283eb14de3ce42c7843f07720902066c0cd01c300bc52b803b083a16d2066c0cd01c200bc52b803b1e7210f4533841d094a10cc1a38a2881c30dac53540cd807613fc0178a57083a12d453785d50e021c7c5268eb114c100be535803b097212d406683e901c2299401780eb14ee0dac5348a73080629bc84c87210e461c44382835109920cba075c0e114ca00bc06683e900761d0c380871f213229bc2018a7281c303341f4803b081a29bc84c87210e2203845348a6b213e0dd453b40e186ce29aa066c45d14e501d6388909e808729ac1b48a6906ee037453b403b8076010c066807506e629d203ac03b01c2295c03a8a77019a010c56d83fb0b0e0d9c53440e180760384537807514ee03340218adb06e60edc53a40e19ad2033601d8a6515b6033401d8a7507ee428c56d84f3007601d453b8a75057a) (q (ReplayFast.packedGroup 6 0x176c2e88bdf0de216a2050cdc101d1027e4578c0b16c201445138603199612045ab40898fd6072a03fd01f0cca278c1aa406f877e19d402b8299026e3b12036c4df002a01b42d784ff00d61174147816907dd01b626f8ea900da0a141478169017901b6036818709be18ac309807b05763d440b481fc80db137c2c8806d0c2601ec03782bb1ea201ec315855503f901be03d819109ee01fc7d2406d8b22137c0368c4d09ee09cc2f7819d056601bc03fc3cd0a4501be0368c4d04e63e940ce406d80da137c0b4406d832201b426f859100de039c70d859104c61e347a882750b6e028c04f8197094e10a403ace1f079101be036859100de37942c884990b6d01b626f828f00d901be2e580a104e101b600a808909be05a445284df0b2216dc20f841907a9015613a827903fd013614e9020802b148c03a8015009a18ac316816f00aa01b475a8de90cbe187c037851103de0fa421280a680df007c03f4055802a0134315806d1d6a01bc2c785ad08ba0152037c015009a184c30f833f00ea007c7ca406d802a013427f862d0c5601d400f816f113e14dc03685911afa10ac28481c280db013429b80150c5a184c30f8eb500ea007c75986b7042e01b419f8ee70ae101b629b84ff0cbe162c052842a809b01b402680151bd20334766828f1c1e116c2e980b0801f003c0374101801e1d3207ec00f1ddd03d6007868a81df003c35c40dd801e1d2a066cecd051e370422d88530163188c30b833e814f3eec074406d9d6a01d46f4880f111d01561468cfa809b407c00ace87095a013403a8055016201b474b852303de053400a836f0d960dd40804015809a01d402a8de900da416c00a878d097612ac48889ad20ca04e200ac04d00ea01546f48015016217e40a680a70d96150407981f512fe04f405d8caa8163013400a863b07c60b7c05880cd0f1a20b413f40cd87c6148c00a80b10242013403a8055003e18ec16f82bf0bf2053425d83ed05ae10bc36580dd06ce0f0c1988333205a062c29e40b18c760b7c05889e304bd02c602680151bd217e40a68e0f196232d46118be1193a13d41fd80cc814f329c65a8be1098a3272036c2df02dd0136053806d0c760b7c03a80550bf205341e183811c2e224c02640a780da18ec0b1815f00ea148c00a8f7907c6015405880f50a4207fc28780ef014e39e4297835f075204941a140ef8a46005402a806d0c760f8c05882df1ef237a40f7821101de071401b82ae81eb007c07a87e507c903d673c801b0a5d03be135815a80db11bc03640b182c6057c29881210a4101b654b806d01620bfc5b983a681632a5c0368b7306d603d2036c07500aa148c0f7814d01623a7c16f8eb700da0f0c4158c2d0e4e1e0c5ce40b18162015474b80751bd20054291801f01fa0424077819303fd04262a0882b043a246447e89171156243207ec075078503be2a6862702be058c30d81e909ca10ea058c0551d2e01d429181ef029a0fa407783c3016103be03a882a816316641b7810080ab12b400a85231d6a015432f86571ef215a454b80ef0162208c32081db1eba0b6c13e800b1e9e07fc26a81ea8163015400a856f00ea37a42ac81f5078620ac2b58cac80ab3ad4058805481df17bc7b840b1895a005429188c103b60f8c63782df0495015600a8eb5095a01d46f4805505be383c05880ef078620ac65640ef8fb21b6428380db89fa41a2058cde91c1e015400a8075003e10242a8854d01b632ba02aceb5095a148c31d805509ba077c520824f1b0e3bb202ac4ad145618ea00ac05501de02c417380150a4637a42568f7901fa062c729824e81fb05ac729824880ab12b407e80b105ce03bc16f80750bf205341c08e171126203c02a40fd875602c46f482e701de0b7c4478d830cca084a077c0b105ce11ba06cc1f50af102c600a828280ff139414e400380062d72026cf8900a90056026801501620b7c2568e8700fe0e0c70b8d83088501fe00a8de9053a01346b48db11d0e0362026cf1b002a12b46f4829d0162057c0b182df00fe01d400f838301de03f40048011009a011c17280ed1a4602ac25d8aba81fb00542568385070637a414e844d15d503be2988e7480ff345c19a401b808239d200ac52303f212b407e8c6f152e01fc2a6801b00ea00040778523003e37a4127829d02120bfc4f180151142392448f82b50bda3762084cdb90d32085445081c5088503f600d800108dd01fe00d800108de12b403a80ef152e01fc1b583c301eb0bfc1d4407f895a006c1be8075000203bc29181ef00fe227c07a880d08ba2f6a03fc4ad152e00046f48cc51bca3acc5a4824e80373d64077837506de0de403a841b00362a5c6d18a808037103c077831908360de41b7837500361534280852300ea007c16f816302be189c30d8f5d1d2e067400883a50682127409381db04e613942ce856c803700dc18c852303de01d400f814d00fe040407e816302be0eb400d882b009a061207eca97113e2fc2077c0fd06f20c6414280751bd22dcc16f80ee8203369c6788c2d173a337c27a81cc81df03bc1ba80370322007c7ab8101031a20ac6d3888a81fb03f4256807500022dcc16f80ef02121b2c6d341098c36189c2a8854d00ea007c6f483c307321a2414e40fd8aa212b403a80010a4607bc00f8de916e60afc31380fd07560f0c47b80ab0732) (ReplayFast.packedGroup 6 0x64e7a384eb0cc5029e3f280a6831f0d1431b418d831a258a0a7ce0f195d05262858a2a828b381c762413b85220ae2093c9b11222149440d411d8ba203ca051cb75174e0ff45cb403d90ee20f4247887c806f00f404383f50a4600dc01e808707ea11bc82f8665014613f41b38d8307861b647fc853c8147028c08e803d08de360c01e846f010e0fd482f83c30db2330a08ec03d0c5218747e483d8814700f404383f50a4607bc2378127023a028c7b38baf1762001c1e183fd06d20e1c379818f1869028e01e846f024e417c05182eb053a312c4dd40a38a460a6c01e830d023a049c04383f503de11bc82f8665000e2ec46c1851d01460fdc0ec8baf027605146c58506828b16e41b18538827700f4186830b010e0fd482f86650276362c2dc836304290476093803d010e11bc82f87e90cca13f478d901d06e6360c08e830b061a04ec15883d8824f00f404383f5006e148a08ec68105d6053c14e882d055a215a01bc2851232202c0798037121a0a6c166408789be039201ed05f02920fd41b1803d160e00541bb814907ea0eac04385b91d6e227c0cd4087802a13e421080451002229445688bf17aa1fbc1608086807b05241fa814503263794147811d208e11741e1803d07d20e1c093411d83260a3c08e8292832705241fa905f06c505264f1817b029238da0bdc4eb160d05261a281490a8601fc14941499c8611720a2c845123203cc82f8831108a0eac0a28285137e0e2c2cf83f503350516032819a823b150c1fa863b04d2219c483881112b6046c4ac410d8a62043207dc049032500d601a81d481db19ec08e40198032083206fc4a709a1028e10d80de813f0eec0a24045846607f2020c80308f500de1de8148806713ec184401b8aa212f2009cb55002a39d45838531008a006c01980ed003e13e411985371b56116a008c0370066148c1ee8e750022004c0208f9901da1eac1f48531000200540f780430db23adc44f880f0c02000c1b58a0f0f3100de20d894c803b1e744c2817b207a1cea006c2d30da1002e175801505d1002601b80fb013e08ec0d78f6701461e4410d8033003a0034004852303de07e44f18a2100160a741d8826714f20fa4782853b0c02070c1978a2f1799002e07d800d013e08ec29189e3144207e40f780a30cca00dc0d78f67043600cc00580090c663da448d86d90a76180470f81c10387309c668860303a2327a0e0ca2f115d06be04f821b006e110a0cec6d900870f0c02140fb833a027a051c09f006e0004072823b002a185c311806b0b5e0f6204fc09f0066148c0ff81bb001a002c4db825d1442076c0d7409f8066148c0ff850f03de06ec11d821b013e028c0ed8f47006e383c3358f67195d028e0198523001207fc28781ed1b7e3c140dd823b043600dc00586651e8e03ec0358c850dfe105c0e0409f8376002c04f86651ed1027e0dd823b05aa20ec59a80330a4607fc0e981ef046e080410d81db1b9a027c36580a3195d027e03583e90a1e00cc01b8f47082e101436580a10006191c504809e8383101404fc2b7013d06ee27c80331ac506be2718ba8833b00dc0004191878210d2036c1f900723d1c14e866300da3b72093c1270a9e064461a8a2719a106460c78a270e3a331c1438b96831f2dec6158c271dae382a0c6c81b135e1fbc4d8418586fa0dfc04884ae829f2a14178414b88b632ba08acfd90e9102c61da8854805f0eac017408f987e2442032c52303720194017800280cb01a401c808f061a0192047cea901c9019602684df0999010e4158002807b0dcc0af4023868a0454771400399d602c4021800300460db466f8c2d07fe0de45ce803d011e33ba031c4fb1ac5000e0018cf100ca000c67880230a06053a001cced01622fac1fd8c2d00c6000a058cf1b004610140318459087a2d62011c45d004633c420e84190085008e22e8063030a30b4011841b17d602cc0f788f503e1008e0c28ce90b021174021841719da018c5ae8c2d039e32b466480231e82052c0f880b119dd0616674858108ba0fa435f871f030a106c5f580d71fb60f2a0c2c6c70e0e11741f4806316ba332401284f3065d02c627c908a80cb018c23c8b5880c7018c0c28efd00ca3bcc0f783e9082610040588cec830b018c021c04317d5018e0248062830707bc37940638066018c79b83e90836332429181ef0b11010620b80408087010c2918cc919d20fcc0f785988087010c0338c2d199201e4678418189fa358a0beca0b074d02463128619012105de0358f8317c105d62998ae082db16d42cb8bf482d72d4c64e8c2316ce32d20b2c879133626e44d0899f166e03ca0b1cdfb0771058604c80f4810f22dc45688bf035e021a0afc23b0525017602e909282b708b461540b199d233c461680b117d505660da902c827b1114696412f803e00d43f2812e827313f480e86cf0a3504de3ee81fe825f13f40028d35151d04b63708254824f30dc5138cd2824b0b4480a4121894e1172088cfd903c60e22020c03f00820582026d01f203a142432b804903c20fd4291900114563ed40ff87290cbe0e5c0f78faf048e013470782211fa619aa084cd77040503a66a58c5f180a28ba073cfdb0471033666586f3185d02c601680b30d8e1a9c35f871f073e0dec2448db4814f00cc73a8531020902966538c23196a01e45f040a381e6)))) (q (q (ReplayFast.packedGroup 6 0xeac74882bf0c7611e478c401b938a010400d806300c901a6035804f17c10196655855680c7006c020804920de0a82027c607135d006e00d8041009200c4150401b801a129c1e08041014a00cc1d58cab00361c5c031814b07063df402789271c2d013e1c184351ef9011e020899d008221bc020899f035a0f044ca855f0f29006e00a800d8082011c0068065003632ac1e0804113ee013c0da8285008201241d580691796223471689e71f8a416439c89710dae026c2b28849048612fc4f740698082029401983ab0a8e01a4444855f18ea19b2034c1ad008201241d5905900fd013e02089a280370eac047804f139227341e0801b1355013e04781ab00ca0b3c034804f138901a6032808f035619c437d8741008201a41d58fc4811f01941e0887d181221dc43c8871059e0eca032c855122e24641d583c1121e006e2af801a801b0104006890d001a019448b400d808214cc38b800d011e271402789c8811f0034032c3ab008214cc748400d808214cc1788047050a02940198049001a220c4fa89f30782151c19e8b6b1a6d0036020899f00ca01041d5800d1345019602088cf01222342027c5470141011e0278047014a017e01b8ecc809f0f040208033009205d47d28c85036a159a023c0410756222a020c52303720294019804900be3ed47c880650caa134c0ff84fb008211741e0804f018637347668047013a2dc45d4808e808f017c0f08fa504fe12c2020c0410092017c03284fb03fe3ed432a81b900660f04027804709c2102c0f08fa5089e12c4216827e808f012402f806503fe0f0402084fb09a606e405280331f4a030c1c18047013a0d947ee8fcb0dfd0106024805f00ca13ec0ff8fb50caa00cc1e0804f0152109c020845a8153012402f81ff0782013c7da8655037200cc0f08fa508a23f4c02386fe80cb0124032906a814b002c02484f91ac502462a3809081430eac33d88d71b1102461d5871707820244050800d18ba27a2050cc5d1255024662e88c8810f157c08440338a46036c019407f817631744b7407b9e3633f2038c0710da60812019c0490066152a036c097119501a64fb899d0cf62712031c7a5055624bc82686f70f49018607284df032608ea019c1ff0063021c0348087003e148c27d851b21161434331806100da41b41f48665068a1424019803100c501b60e4811f14f206246f3829c80d3002c11d4063801624140f788a5125233ec6188157145e2fbc1c78ccc80c30184021806900ca148c065806c80c301a429183c300bf01940f0806c806313ec28d80150cc5007e22e841d0062007c03f8193010e057a022c6f316f500c6018804900c500c60058031010e08ea018c471001600dc043838508f213ec20a8dff0b6e05c42c78ea904ed005e287851b20be00c4291801703f607bc02f84fd09f2086c11b8247190a19ac05280a10c52048409e40178a4607ec0f7805f008a13e426a84d30a1e01ec5f0859b00c2005c133826302d501ee75a84d309f216e42cd405f808a13f427c84d509a608dc02f852303f6076c2cd8f31002e28846df87dd0932114c78c40619e5a166a02fc03105c6383a022c2dd006313e411d40238b8a0a442c9401d803a158a00dc1ad13a5004631f86490af5002e00581af0016148c0f7837710fe0f0c1ba817b004607dc36c80310536006c00087e51b7211745eb80111d6e0fa413083008063148c011800b078607dc36c83ab050a150406c402380160dac1ba83c310fe13e401b853d05fe05240cb80ab089e1bfa005c523032600e403d80c5017e0304030836b06ea21fc1bb802307560194142835d0016071c071865907ae051c1748044801707bc02f85130016050c018891b043d017e44f80bc8047031403d8523002a0ddc43f836b09b2008c39280388047017c0308195017e008c0ac83ad07ad006e00d85510cfe0194000831708b611740c58043094e063c54b833b141611b200dc5510122019400f8523053618c416c800108b61174021801b1efe0f4c2178e4d182d02461ba8065035d01060f08450805f17e40b6402b89fa419a002c09d0e3100060028065008600041b783750271000600280650002010c2a8801f00560ddc1b889e305fe0e82015c00109d6001403280010aaa010c33f8551003e2f6c2378c6f152e0c5c0c782fb0312062c26e81c900560ad4054802e80030014583800106de21fc0328139008500be0938962800b001484b867f0191001651580050a4500ae7bf8a0b17a10016831812900560dbc1ba8139000900ae02082310aa6278c09481fb0f0a01240c9802f014e00ac218818c8083154c09481ef068a0c9c18883130312062c32b87e50326278c51582ff0f3e282c5e8812f005e06640e0402f8122064c29181ef06ee00bc062821b0d9603a2017c04106ee061429181b903de00bc13d4185830a061c00084a90aa6358c0dd89ce830f06142538b06830b070c0c2404187d201040c381c380d6059c1148442830f0fa4020818580d6059c709404187d20ddc0208631030a154c17084af0c620fa42da89d508d60f641878c05005e1b2a0c2c0410c622f5c7018fc280830104048c091160d01061f4837706e215542a98001064e2cd418881851792061c415804118090706415827a835f1b2c0014137873604da00ec48f0039066e2af8679072103de384808501ed) (q (ReplayFast.packedGroup 6 0x105c20d83e90042148c0f786f3199e332c301839f00522e5a010c021186a33f429181ef004a0fa420d86f319a100960128b6301f60082012c021004a01ec668402580a60084195834b181633f4001801f0882341467b83f1186a009400f8d0509e60cbc38486c9039e32cc291803703de086c5174021818600846688031020630d40c18522804330d40618bf3015e2d8c01080311a0a33f429181ef01661b1c34a802b000600dc1b9836704362e9468080d119c900ae0158cdb015e0d22061ccfd015e060465980af16c6334400f8103186a07cc37940af99fa00d405787090d922fcc61a801f1a0a019c05940af99a22fcc6db801f1a09029603a806500921bc403f4095858a01fa040c86f010201cc4ca408b8ce6022c3b3877d0c15022e35086af035205fc74e4073933e03cc039886f02360f6c4b0897b0f42148a040c07300b2267406180a5015e131c39e870d000201cc1c3899f0116066c1a7834c80e3123c6f0873b0eb21ac439c86e90e8a0efc33782f51d2a0a9409a815d0bca1bc4040860f0b06044c06c80f5012a01c2061c679133d02f66fa82f6804f0b2c013402f87d200ba05cc0010c6502b60008dd4801f13b4007409f80b2027a020c3bf1cce02e2009c1551165002e08684e68003002c0008b0680170004005854d08de28ac0a482ff0726425c2878043019603240cb8ff90502071428f80bc8003000400f80ab0006154c000801306ea1e441b583770186002c0568b350436416c2a7852303de1804584842f1b9e07640208b97078a331a061c553001602b459a80010436101c055800306ee0dac1ba801320b6030c29181ef0c022c2421783290229030e0058d628027002c0098d62815b005c02180ad0aa640041d585550d02154c29180010186150417e8e0f0af1030e005811108b502b617f80ac803b22fc00e898e80030004005814f001613e451582ff0cca0e4c2878b8b032e030c1d58a8f1279030e0618002815b15bc05680c8818b0b84451403f91c623bc451831f11d100d601a803f027e031206dc9cd139221f4098898681b30be404b80ee8077086c01d40198ab6370a006c00d0031032e006819c819300340be40a7801a029a063c00d1879004e006801280870034021405d801a0172062c00d025d030e0068a0a818300342f840bf801a135a05dc7e9123d02be00685b08157003436540a9801a088a052c00d063902863f48ca8813b003444e409b801a075a048c00d1b71023e006879a811700341e14089801a1ff2043c00d103501fe006881680eb00344124073801a2062034c00d10290196006881e80c700343fc4061801a201202bc00d101501560068812809b00343ff404b801a2082024c00d1001011e006881c808330845bd8bdd184e1cdc61b403980ae3f1c39f869d0289001638a8004806703cc1458978804f1794025401b8aba06fa00cc8210d7a246200bc00d035d00160028f7a801b01240638005800a197c32a85bd002e003402080490756133415085230032116c2e981ff1c1e3e940b484b1057e067c0da80f31f62069200cc0490082001432f80170caa13341508019029600340028655014a0124020865f002e13341508523003204dc0f7821b00660eac7078cab04ce01540b482bf1d22177c0bc8b4f011210e4079401980920104002865f002e195426682a10ba6053a002c04d00320014251800d002e009c19f801b1836058c6fc851a804f005c020868080370064002800d014a059c11d4019800a0da400c8005002e003410d80a5006602bc013804700c2006c6638b9719a201cc2958ae50d1e1a546cf86c706ae117c257841519a62cc4613401b8756001423e8019008e01840198027001a086c0528049015e018c5a18b630f0e2d6c00d80392101018e00c8047068e01840198027003e01945cc8cdd07fa018a032c01f00c200cc013800d043609440318ba71faa2dea031c00d04360294057806300e6339c7ea8c2a80c71e2c045877f1a0901860528033001a086c02480af16962f945ba8bf317d201cc3c58347003e09445f3404780322fbc00c8033004e0294002847d001a086c1d580af19c22e8467e8ccd00e64204277878b00732e04043860680372d0c5b18d9b16b500660068009020a00140358dc900321eac01980490dfd001605280330706006c052800d009200e47cf8c83000900e600b800d008202940b48237009a0bb45ff8190803702940068033180208da00bc00d00c20124006801b050a00e40f08017002a029401984a71c86011c1f1842f05ba404a01cc01b0082383a00bc01702d2003200bc01b0082003470782850092078419b82dd002a01ac01980390b9a174c22b85c91472005c739403981c209fa00dc3c10a46018c006804900723ad400d8041014a00cc1d58499070605dc23e82f280c7012401c8063086a17b41b4814b1f4a11dc1e8902920d5018e05280651cae018a032c3691ef1018e61d800c803700340528033002a006c03483c1094e390c0a582dd0d0e0f7c0a88047809200340f080a5094e0f8c01983c10f560024082807501bd006e02080490541003600d83ab008e003414280f8801b003400a801b008e029402483ab00c611f4253822500d611745af8cfd174208bc42a4063801a006c02380a50756018c74882bf003e18ea031c00d0036011c05280330092) (ReplayFast.packedGroup 6 0xa5414588a3005a22ca013c0f30016001c05c883d001a00440248de10e7a1ddc00f88ad015601bc45189a111662f7c1da829104b2074c461859f015a0c82004c1b705c205bc004810a801b001c1f4800b08fa122c23f802b001a00a401388c2801b002c245800707d20044040800d00921acc1ac400d801600440408001002a01d40838323057e00341a7835b033626aa015c00b0916001c00188a5002a2472014d0350bda005445d402782e6041a00fc00b003e122c00380110fde00ac024401f802202ac079800b0982006639f876111f5001e00380f2802f0afc72a40078016069c00880ab091a09b40038081002e007c39f8761191625fa003c017005e007c142800b0022053441d80290fde001c4b64017803200bc00f8285002e002c0d3801101561234136873b0eb200dc040883b004d00de00b8011005e006400f802d00d2002c000832311e200cc15f8e4e8053004441d800700e9009e4d08467130e009c4bc4019803e00640308f8500c5006600580110156123401a80290032169c2ec40358aba3a92014c00b034e0044055848d04da007c01780350e761d640a680270052238c2338df511c1006600581a7002202ac246826d003e00d43da87b30006176424685a10ff60064752403580161cfc3b080110156000c7c280eb20e217642ae855b0b4a16842d387a90f4e370a017c00b034e0044055848d04da1cfc3b0800300ae1eec3db80eb20e217642ae855b0b4a132a00fc00b002200760d382aa802f002c0d3801101561234136873d0eee053433c8017003a023414280110156002c41d884d000e21f200ec00b034e0044055848d04da1cf43bb800b002219e40018fe310a9005e005808105162db2008c0ab00062464005801f01020044171801d1399004600f80810016012c0018919000203cc33a8011046a21e41008fc70e7200bc0e98017117e2cd400a8285013e273200bc04b0362005c4b4846713421b644c78983134e0bd409a811702c1005e00b804a805f3f1c39c86d700961b9c4c189a112d2025c11f4011801603cc025801110f100763e887d500960b54170801c804b000411d401f90f2002c09188eb01f219f4181804b050a2f2c0b28969002f025c66c401191d606c45da8038801b128c0a0800d02dd003e0058cd910f9003623a8d690705002e005800d138a019443b800f01e604744d0811b12cd003e43b800d1f0a23a2005c00b10ed003607989c5015601940458876801701940558081021e03ca003c3e900d600bc04d85970bb2181a001c00100ce007c001804d051e014c001c003000e005c6e080350042013c00685228007001c00b8dc1051e00d46c1800300ee024c5d88bcf004213bc18d806704360fa43a187010e121c146cf871f0d521d3c0058baf0f4601046258b17042e091401f8527001e0ffc022822d01a6201c54c8c15185e06f42c08c8d01ae36d411c84cf08c61d1c2ff86f5034204642e185050201003e01a803a8017019c20b804c800700d45d88d830402008429181ef004a001c001828500b6010c0208baf00f22dec54c800e80070044382874f0006370400887010e3e0084291800b001a009400381ef006a2ec403386030a3a105c1ff8baf01ce0332008c00b006a2ec45e787430041000e0058025000e000c0108035176213bc6c1821b1e86010404886651896085a006c00d002226c42a38a1305220a5c4eb89eb134202fa005c025000e000c147803507d2002c0274003806e0fa400680030b6a001a001c0351762019c02783f707e2000c28e84e1185d00de1478067006e2ebc7b3804d851e00d40284043851e00d40214037969a0084026812b1d9e005e033821b006e005a02dcd83051e003410d8c4b1ae60bbc06781b70a510136147803517620084006821b002201340208c4b007612a4177404d801a01345e784ef01aa01745bd805b1b59017607b8e0a80a3014401040539ece019a021c02100ce12440338f67008501162a0803500a6028c022405397423d9c2a0803500a30e0c021c5411d9a010c2a08bb700fa14fc0538e3d000622ba021c35b0085013e5d783fd176101360268547011100d610d803500be005a020cc21045a2e4201fc15b173500d601a8180804b007c7664011912e151c4d8400d804a018c00a883d034621e4000800d007e031c43b80411fca1fb404c87390e7e1d1443488710dd21a743b086fd0ade1b6405b8f0703a6017404089a1041203cc2ed82c7002215f2012c00d002a0094035805117de026c0278d5b0cf2130a028c45d004b014400f805107d2003400080150bf22e9c029851508022dec5d78025173d014e00683e9008b2e5c29181ef008901465d0800d80023b3400f801500a602a410d800d000200841178227007e0f8c7bc80ab00863f94748873900e61ba44a582fb00a202140238e7f00fd019e0008ecc80a72624032403f894e014c317803e80a7005c23e80010042005410d812100a608bc00684a706e601ac7e180c11172171c043405382422e82028c8bb1cfe22d201fc00100421174115403183a6032a016c7a1008500ae00a80748053239404e8125114500960168067073d001604e803e8007009401480210056007c5b28f1b19a600141a58002800b019c78d87730a761b240288441056e0da40028ce68057007c5d34029803e001c012c45d080a))) (q (q (ReplayFast.packedGroup 5 0xc00d82350402001423e800908ce0044055800b00261564230803d01e601bc64c89a1002202ac0058fc70e7a1ddc0d885dd00b23f8430180da8027000c000801b046a082c100800508fa004c017863b06420a7c0f380a0802703cc1428003000a11f400d800908ce002c0088679015600f40378fc719321cf44d086ab016a04cc7558012801327fc59a82e10012195c0ee896b02dd00a62f690348037000c01580110002002c463884f003600ac00a801101022c9c0168033058600a2015c00100220204001801b00420014005835906460afc304802d046a261c10382891a31009e04080110646002a00dc00b010202ac4ee80f8800b0004001800b002200140408e83057e37843a286fd004e00ac7278081002212140768d18800b00c400184670056009c00d884b003e23bc47187b30f6a002c0088de10e761ac40d880051146020c44382cb01e201c200dc0f30062000c233802b0036002c0088de10e7e1d8439d87590d621ce411e81b1015601bc838864d0ab2079443e87a910da005c6ab883c8063009c0058011000e239c079806f10e500ae013800b002237843a286fd000600ac41d808113ba2c9a015c003001600446f087450dfa0a145938e810101009e016801b8006001c000801b12fa009c4c3802b10760a7c017c2e31bce062c8198e430bd216bc126402b8036002c0088de10e8a1bf40138987002a22cc001800101023a0c16182bf1c9e25e2013c00b0022378400d87c70e8a1bf439d87590d621ce411e81b1000619e4055886b01e63fbc040846712f217942d180271166005c0ae8e950de217042df81be804f000c003897d003f2cd44ff86570b76077405d8bbc8037002c055801b01020bcc14580f28037002c0088de10e761d64358873d0dca1ce40d8803101e6000c055800b0b8a1b9c3d480b9002202ac00184670bb608f4005800117be005c81f8574802f1ba433c815d0bca0a9474a80fd05961bc42d18e0d0b06006a006cde10e7a1ddc33c8fe28007000c02b885500b2000c008800b00ae2154079806f11be005c0068081015601b462a89a111f9005e001885500ae004405580f304ca005c142808a802f005c0068081000e000c48883150f32127c3298dc4802f000c00588a51246120c48a800300020034040867f01e6001c48890250b3e015c00885d90015003600180ab0606223a003c003002e001c46f800b00ae0044079806f10a9001e001801f002e23f400388a5001600340408de9134203cc48e80b112110036005800d0022000c00b80571bc21d1437e83031f762c9a00bc00d001600440558027010206cc13687450dfa005c012402981e6) (ReplayFast.packedGroup 4 0xafc0044005800a009a004c02500050016001800d05c6002400280970022002c33c80ab001d003600180050022002c0008235040237bc3fa86da800b00240028003002202ac005800112da0b8c079886900de3f1c470873d05461ddc4ae800d004611f413740098a4603cc00880ab0016006c7e3873b0eb21ac439c801300062cd400281b10002002424787ef0f8a00a400b903b12bd00a600581b10022193407f401b800a004400587ef10d1004e00185f90022002c000829b002621ac01085c500361ce46f0803d02e63bfa00dc011000a21a42b082f9001606c433c80ab01ba17f405e4013800a001c008800b00261fbc4b1401380160a1400180110cf2004c00490371779004e008800b091e046c006c0050022002c006895c80130014008800b0fde22b2002c01b0006004c17180ab0016001400489a1130e03cc426887c8013006c001801305c60014005801111de03cc037887c800b03cc002800300360044005848f002600a406282e308fa0024037803c8053000c002847d00360024005848f00260b8c05589a1116603cc426803c8027001400d8001000611f4004802908ce0044055800b046a0804009883b075e00f407981d300de1b9c64c89a1130e123c5ef402988fa000c003800b1172120c24789ad005226d2009c2850002)) (q (ReplayFast.packedGroup 3 0x1403a85450012023c00180ab001601240d3848f130a049401a87390e76020437486b10eb2119c03f80a5054a005c2c281be801f08d402380630402120c556873d0e721aac374872b001e01fc2f38e7f055211940a9813b0d0604b2007c007000a021c00185ef206500260078303000a02ac005800901f2383c14a802d00c100660d380139ed60152007c081000a003c03a8e810005003e0058005001a012400180ab00020c7c81d807e801b00240798005000602ac005800100c6003404089c7057e005411a8075040e0252006c0050012001c043801f000500260798005002202ac005805500c600647e34005800a) (ReplayFast.packedGroup 2 0x2c002800d002a01240d3801101e600040408003052a383c030802d0025000e002801101e6002c0068015003a0122000c005001a00540248009000e021c001800b002219e4055800110760b8c5fe8285001d003600280110002008400580f3001a012400c823d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23657 : (runProg 6 (evenMask 217) (s23657,get4 s23657 0) p23657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h120 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4754 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5834 u112 112),Z1023,Z1023⟩,⟨Z2164,Z7133,Z2164,Z2164⟩,Z3191⟩,⟨⟨Z249,(R Z4983 u76 76),Z249,Z249⟩,⟨Z1392,Z6127,Z1392,Z1392⟩,⟨Z2351,(R Z7378 u44 44),Z2351,Z2351⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨Z492,Z5320,Z492,Z492⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6566,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3632⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R Z1974 u70 70) 102),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,(R u49 Z2920 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R (R Z5870 u112 112) u120 120),Z1083,Z1083⟩,⟨Z2180,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2180,Z2180⟩,Z3215⟩,⟨⟨(R u79 Z334 79),(R (R Z5053 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6194 u82 82),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2382 102),(R (R Z7494 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3399⟩,⟨⟨(R u79 Z555 79),Z5346,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6634 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z7662 u44 44),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,Z3701⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2024,(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),Z2024,Z2024⟩,Z2968,Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4910 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),Z6002,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,(R (R Z7233 u44 44) u82 82),Z2219,Z2219⟩,(R u63 Z3233 63)⟩,⟨⟨Z397,(R (R (R Z5113 u26 26) u90 90) u124 124),Z397,Z397⟩,⟨Z1502,(R (R Z6353 u24 24) u88 88),Z1502,Z1502⟩,⟨(R Z2475 u44 44),(R (R Z7520 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R Z5399 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),(R (R Z6714 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R Z7718 u44 44),Z2753,Z2753⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2060 102),(R Z7005 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3023 63),(R Z4298 u112 112)⟩⟩,⟨⟨⟨Z179,(R (R Z4948 u76 76) u112 112),Z179,Z179⟩,⟨(R Z1285 u90 90),(R Z6051 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R Z7276 u82 82),Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5208 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1540,(R Z6431 u44 44),Z1540,Z1540⟩,⟨(R u113 Z2533 113),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3560⟩,⟨⟨Z704,(R (R Z5420 u26 26) u90 90),Z704,Z704⟩,⟨(R u102 Z1906 102),(R (R Z6802 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z7789 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3829⟩,⟨⟨Z951,(R Z5694 u112 112),Z951,Z951⟩,⟨Z2131,(R (R Z7083 u24 24) u88 88),Z2131,Z2131⟩,(R (R Z3097 u44 44) u52 52),(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4781 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1052,(R (R Z5847 u112 112) u120 120),Z1052,Z1052⟩,⟨Z2168,(R Z7158 u44 44),Z2168,Z2168⟩,Z3197⟩,⟨⟨(R Z269 u38 38),(R Z5004 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1400,Z6139,Z1400,Z1400⟩,⟨Z2358,(R (R Z7404 u24 24) u88 88),Z2358,Z2358⟩,Z3324⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1631 u24 24),(R Z6582 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7600 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3641⟩,⟨⟨(R u79 Z743 79),(R (R Z5521 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,(R Z6926 u70 70),Z1978,Z1978⟩,Z2935,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4855 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,(R Z5955 u70 70),Z1093,Z1093⟩,⟨Z2184,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2184,Z2184⟩,Z3219⟩,⟨⟨(R u79 Z343 79),(R Z5084 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1473,(R Z6203 u82 82),Z1473,Z1473⟩,⟨(R u102 Z2392 102),(R (R Z7503 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3420⟩,⟨⟨Z577,Z5351,Z577,Z577⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6654 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z7669,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3719⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R Z6970 u70 70),Z2029,Z2029⟩,(R Z2989 u26 26),(R (R (R Z4067 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4920 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R Z6010 u44 44),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2236,(R Z7255 u82 82),Z2236,Z2236⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5140,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1509,(R (R Z6366 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u49 Z2510 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R Z5404 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1825 36),(R Z6731 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2776 u38 38),(R Z7736 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3769⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5583 u26 26) u90 90) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2105,(R Z7018 u70 70),Z2105,Z2105⟩,(R u63 Z3037 63),(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1343,(R Z6071 u70 70),Z1343,Z1343⟩,⟨Z2326,(R Z7282 u82 82),Z2326,Z2326⟩,Z3264⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1547 u90 90),Z6479,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5428 u26 26) u90 90) u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1952 102),(R Z6834 u44 44),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2847 127),(R Z7818 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3835⟩,⟨⟨Z965,Z5731,Z965,Z965⟩,⟨Z2136,(R (R Z7087 u24 24) u88 88),Z2136,Z2136⟩,(R u127 Z3151 127),(R Z4660 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4798,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R Z5851 u120 120),Z1070,Z1070⟩,⟨Z2172,(R Z7166 u44 44),Z2172,Z2172⟩,Z3201⟩,⟨⟨(R Z273 u38 38),(R (R Z5032 u76 76) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1404,(R Z6151 u44 44),Z1404,Z1404⟩,⟨Z2367,(R Z7429 u44 44),Z2367,Z2367⟩,Z3375⟩,⟨⟨Z512,(R (R Z5333 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1653 u88 88),Z6598,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),(R Z7647 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2001,Z2001⟩,(R u113 Z2947 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4887 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R Z5963 u82 82),Z1111,Z1111⟩,⟨Z2188,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z2188,Z2188⟩,Z3223⟩,⟨⟨Z357,Z5094,Z357,Z357⟩,⟨Z1482,(R (R Z6215 u44 44) u82 82),Z1482,Z1482⟩,⟨Z2401,(R (R Z7508 u24 24) u88 88),Z2401,Z2401⟩,Z3452⟩,⟨⟨(R Z590 u44 44),(R Z5370 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1755 102),Z6670,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2727 113),(R Z7680 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3746⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z2037 36),(R Z6976 u70 70),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R Z3012 u124 124),(R Z4174 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4935 u76 76) u124 124),Z139,Z139⟩,⟨Z1181,Z6022,Z1181,Z1181⟩,⟨Z2241,(R Z7261 u82 82),Z2241,Z2241⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z408 1),Z5147,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1516,(R (R (R Z6383 u24 24) u44 44) u88 88),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨Z678,(R (R Z5412 u112 112) u120 120),Z678,Z678⟩,⟨(R Z1892 u38 38),(R Z6788 u44 44),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),Z7758,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3810⟩,⟨⟨(R Z889 u26 26),Z5600,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2110,(R Z7026 u70 70),Z2110,Z2110⟩,(R u127 Z3062 127),(R (R (R Z4409 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R (R Z6081 u44 44) u70 70),Z1369,Z1369⟩,⟨Z2339,(R Z7288 u82 82),Z2339,Z2339⟩,(R u63 Z3268 63)⟩,⟨⟨Z460,Z5236,Z460,Z460⟩,⟨(R Z1552 u90 90),Z6519,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3596⟩,⟨⟨(R Z723 u70 70),(R Z5461 u120 120),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u102 Z1958 102),(R Z6877 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2855 u120 120),(R Z7836 u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3849⟩,⟨⟨Z973,(R Z5743 u112 112),Z973,Z973⟩,⟨Z2144,(R (R Z7091 u24 24) u88 88),Z2144,Z2144⟩,(R u127 Z3162 127),(R Z4696 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4815 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R Z5859 u112 112),Z1075,Z1075⟩,⟨Z2176,(R (R Z7183 u44 44) u82 82),Z2176,Z2176⟩,Z3211⟩,⟨⟨(R u15 Z309 15),(R (R Z5047 u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1414,Z1414⟩,⟨(R Z2373 u38 38),(R Z7456 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3392⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1657 u88 88),(R Z6611 u44 44),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z7653,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3683⟩,⟨⟨(R u79 Z752 79),(R (R Z5536 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2013,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2013,Z2013⟩,(R u113 Z2956 113),(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4898 u112 112) u120 120),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5994,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R Z2212 u44 44),(R Z7219 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3227⟩,⟨⟨(R Z377 u24 24),(R (R Z5108 u26 26) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1496,Z6267,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7515 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3463⟩,⟨⟨(R u15 Z634 15),(R Z5393 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,(R Z6683 u44 44),Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z7700 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z2047 36),(R (R Z6987 u44 44) u70 70),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R Z3016 u90 90),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4941 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1273,(R (R Z6035 u70 70) u82 82),Z1273,Z1273⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7270 u82 82),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z426 1),(R Z5179 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,(R (R Z6395 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3538⟩,⟨⟨Z691,(R Z5416 u120 120),Z691,Z691⟩,⟨Z1897,(R (R Z6797 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2806,Z7765,Z2806,Z2806⟩,Z3823⟩,⟨⟨Z941,(R Z5640 u120 120),Z941,Z941⟩,⟨Z2116,(R Z7032 u70 70),Z2116,Z2116⟩,(R (R Z3092 u44 44) u52 52),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R Z6102 u82 82),Z1382,Z1382⟩,⟨Z2345,(R (R Z7313 u24 24) u88 88),Z2345,Z2345⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z482 u26 26),(R Z5289 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z7556 u24 24) u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),(R (R Z5509 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1967 102),(R (R Z6896 u44 44) u70 70),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2883 u24 24),Z3861⟩,⟨⟨(R u116 Z1005 116),(R Z5819 u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2154,Z7121,Z2154,Z2154⟩,Z3177,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4764 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5838,Z1025,Z1025⟩,⟨Z2165,Z7136,Z2165,Z2165⟩,Z3194⟩,⟨⟨Z258,(R (R Z4987 u76 76) u112 112),Z258,Z258⟩,⟨Z1393,Z6130,Z1393,Z1393⟩,⟨Z2352,(R (R Z7399 u24 24) u88 88),Z2352,Z2352⟩,Z3317⟩,⟨⟨Z503,(R Z5323 u112 112),Z503,Z503⟩,⟨Z1606,Z6571,Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3635⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z6913 u70 70) u82 82),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R u49 Z2921 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,(R (R Z5872 u120 120) u124 124),Z1084,Z1084⟩,⟨Z2181,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2181,Z2181⟩,Z3216⟩,⟨⟨(R u79 Z335 79),(R (R Z5059 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R Z6195 u82 82),Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3412⟩,⟨⟨(R u79 Z556 79),(R Z5348 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6635 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z7663,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩,Z3703⟩,⟨⟨(R u15 Z760 15),(R (R Z5541 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2025,(R (R (R Z6955 u24 24) u70 70) u88 88),Z2025,Z2025⟩,Z2976,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4916 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),Z6003,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,(R Z7241 u82 82),Z2223,Z2223⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5114 u26 26) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1503,(R (R Z6354 u24 24) u88 88),Z1503,Z1503⟩,⟨(R Z2477 u44 44),(R (R Z7521 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R Z5400 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z6717 u24 24) u70 70) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R Z7723 u44 44),Z2755,Z2755⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7008 u70 70),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u63 Z3024 63),(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4949 u76 76) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R Z6059 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,(R (R Z7278 u44 44) u82 82),Z2312,Z2312⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5223 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1541,Z6454,Z1541,Z1541⟩,⟨(R u113 Z2534 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨Z709,(R (R Z5424 u26 26) u90 90),Z709,Z709⟩,⟨Z1911,(R (R Z6804 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u63 Z2824 63),(R Z7790 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3830⟩,⟨⟨Z952,(R (R Z5702 u112 112) u120 120),Z952,Z952⟩,⟨Z2133,(R (R Z7084 u24 24) u88 88),Z2133,Z2133⟩,(R u63 Z3127 63),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4785 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R (R Z5848 u112 112) u124 124),Z1053,Z1053⟩,⟨Z2169,Z7159,Z2169,Z2169⟩,Z3198⟩,⟨⟨(R Z270 u38 38),(R (R Z5008 u76 76) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1401,Z6143,Z1401,Z1401⟩,⟨Z2360,(R (R (R Z7406 u24 24) u44 44) u88 88),Z2360,Z2360⟩,Z3325⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1644,(R Z6583 u44 44),Z1644,Z1644⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7623 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3642⟩,⟨⟨(R u79 Z744 79),(R (R Z5525 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z6928 u70 70),Z1989,Z1989⟩,(R u113 Z2940 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4879 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1094,Z5958,Z1094,Z1094⟩,⟨Z2185,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2185,Z2185⟩,Z3220⟩,⟨⟨(R u79 Z344 79),Z5087,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R Z6207 u82 82),Z1478,Z1478⟩,⟨Z2393,(R (R Z7504 u24 24) u88 88),Z2393,Z2393⟩,Z3434⟩,⟨⟨Z579,Z5365,Z579,Z579⟩,⟨Z1712,(R Z6655 u44 44),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z7671,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3733⟩,⟨⟨(R u15 Z764 15),(R (R Z5565 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2030,(R Z6972 u70 70),Z2030,Z2030⟩,(R Z2990 u26 26),(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R Z6011 u44 44),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2237,(R Z7256 u82 82),Z2237,Z2237⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z404 u88 88),Z5142,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1510,(R (R Z6371 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u49 Z2512 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R Z5406 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1831 36),(R (R Z6734 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2778 u38 38),(R Z7749 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3771⟩,⟨⟨(R Z886 u26 26),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2107,(R (R Z7022 u44 44) u70 70),Z2107,Z2107⟩,(R u127 Z3056 127),(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1350,(R Z6075 u70 70),Z1350,Z1350⟩,⟨Z2327,(R (R Z7283 u44 44) u82 82),Z2327,Z2327⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1548 u90 90),Z6490,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2541,(R (R (R Z7547 u24 24) u44 44) u88 88),Z2541,Z2541⟩,Z3591⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5429 u26 26) u90 90) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 Z1953 102),Z6837,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2849 127),(R Z7823 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨Z967,Z5737,Z967,Z967⟩,⟨Z2141,(R (R Z7088 u24 24) u88 88),Z2141,Z2141⟩,(R u127 Z3152 127),(R Z4678 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4799 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1071,(R Z5852 u124 124),Z1071,Z1071⟩,⟨Z2173,Z7169,Z2173,Z2173⟩,Z3208⟩,⟨⟨Z300,(R (R Z5033 u76 76) u120 120),Z300,Z300⟩,⟨Z1411,Z6155,Z1411,Z1411⟩,⟨(R Z2369 u38 38),Z7437,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3376⟩,⟨⟨(R u15 Z513 15),(R (R Z5334 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1654 u88 88),Z6603,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z7648,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3666⟩,⟨⟨(R u79 Z749 79),(R (R Z5531 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2002,Z2002⟩,(R u113 Z2952 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5978,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2189,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2189,Z2189⟩,Z3224⟩,⟨⟨Z368,(R (R Z5102 u26 26) u90 90),Z368,Z368⟩,⟨Z1490,(R Z6219 u82 82),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7510 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3456⟩,⟨⟨(R Z591 u44 44),(R Z5371 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 Z1756 102),(R Z6674 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2731 113),(R Z7681 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3747⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5570 u26 26) u90 90) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,(R (R Z6977 u44 44) u70 70),Z2038,Z2038⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4197 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4937 u76 76),Z141,Z141⟩,⟨Z1235,Z6023,Z1235,Z1235⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7266 u82 82),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z411 1),(R Z5168 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1520,(R (R (R Z6384 u24 24) u44 44) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2526 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3524⟩,⟨⟨Z688,(R (R Z5413 u112 112) u124 124),Z688,Z688⟩,⟨(R Z1893 u38 38),(R (R Z6794 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),(R Z7759 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3813⟩,⟨⟨Z917,(R Z5605 u120 120),Z917,Z917⟩,⟨Z2112,(R (R Z7027 u44 44) u70 70),Z2112,Z2112⟩,(R u127 Z3063 127),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1370,(R (R Z6083 u44 44) u70 70),Z1370,Z1370⟩,⟨Z2342,(R Z7289 u82 82),Z2342,Z2342⟩,(R u63 Z3269 63)⟩,⟨⟨Z470,(R Z5245 u124 124),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6527,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u15 Z727 15),(R Z5492 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1961 102),(R (R Z6884 u70 70) u82 82),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2880 u52 52),Z7839,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3854⟩,⟨⟨Z984,(R (R Z5747 u112 112) u120 120),Z984,Z984⟩,⟨Z2145,(R (R Z7093 u24 24) u88 88),Z2145,Z2145⟩,(R u127 Z3164 127),(R (R Z4710 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4819 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5863 u112 112) u120 120),Z1076,Z1076⟩,⟨Z2177,(R Z7184 u82 82),Z2177,Z2177⟩,Z3212⟩,⟨⟨(R u15 Z320 15),(R Z5050 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1425,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1425,Z1425⟩,⟨(R u102 Z2379 102),(R Z7469 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3394⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R Z7655 u44 44),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩,Z3684⟩,⟨⟨(R u79 Z754 79),(R (R Z5537 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2015,Z2015⟩,(R u113 Z2958 113),(R (R Z3995 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4900 u112 112),Z88,Z88⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5995,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z7222 u44 44) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3228⟩,⟨⟨(R Z378 u24 24),(R (R Z5110 u26 26) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1497,(R (R Z6294 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7516 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3465⟩,⟨⟨(R u79 Z645 79),(R Z5395 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z6686 u44 44),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z7703,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2048 36),(R (R Z6996 u44 44) u70 70),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R Z3017 u90 90) u124 124),(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4944 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1280,(R Z6043 u70 70),Z1280,Z1280⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z7271 u82 82),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),(R Z5183 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,(R (R Z6399 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩,⟨⟨Z694,(R Z5417 u124 124),Z694,Z694⟩,⟨(R u102 Z1899 102),(R (R Z6798 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),Z7768,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩,⟨⟨Z948,(R Z5643 u112 112),Z948,Z948⟩,⟨Z2121,(R Z7033 u70 70),Z2121,Z2121⟩,(R Z3094 u44 44),(R (R (R Z4415 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R Z6103 u82 82),Z1388,Z1388⟩,⟨Z2347,(R (R (R Z7315 u24 24) u44 44) u88 88),Z2347,Z2347⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z483 u26 26),(R (R Z5307 u112 112) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6551 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R (R Z7557 u24 24) u44 44) u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R (R Z5510 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1971 102),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R (R Z2884 u24 24) u52 52),Z3863⟩,⟨⟨(R u116 Z1006 116),(R Z5824 u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2155,(R Z7123 u44 44),Z2155,Z2155⟩,Z3182,(R (R Z4747 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z5839 u112 112),Z1046,Z1046⟩,⟨Z2166,(R Z7153 u44 44),Z2166,Z2166⟩,Z3195⟩,⟨⟨Z261,(R (R Z4988 u76 76) u120 120),Z261,Z261⟩,⟨Z1394,Z6134,Z1394,Z1394⟩,⟨Z2354,(R (R Z7400 u24 24) u88 88),Z2354,Z2354⟩,Z3318⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5325 u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1629,Z6575,Z1629,Z1629⟩,⟨(R u49 Z2607 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3637⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R Z1976 u70 70) 102),(R (R Z6915 u70 70) u82 82),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,(R u49 Z2927 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4825 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1085,(R Z5935 u44 44),Z1085,Z1085⟩,⟨Z2182,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2182,Z2182⟩,Z3217⟩,⟨⟨(R u79 Z340 79),(R (R Z5074 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,(R Z6198 u82 82),Z1470,Z1470⟩,⟨Z2384,(R (R Z7501 u24 24) u88 88),Z2384,Z2384⟩,Z3417⟩,⟨⟨(R u79 Z557 79),(R Z5349 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6639,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),Z7667,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩,Z3704⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2027,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2027,Z2027⟩,Z2977,Z4046⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4917 u76 76) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6006,Z1167,Z1167⟩,⟨Z2229,(R (R Z7243 u44 44) u82 82),Z2229,Z2229⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z401 u70 70),Z5116,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1504,(R (R Z6362 u24 24) u88 88),Z1504,Z1504⟩,⟨Z2478,(R (R Z7522 u24 24) u88 88),Z2478,Z2478⟩,Z3493⟩,⟨⟨(R u79 Z657 79),(R Z5401 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1819 36),(R Z6721 u70 70),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2764,(R Z7725 u44 44),Z2764,Z2764⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R (R Z7011 u44 44) u70 70),Z2083,Z2083⟩,(R u63 Z3025 63),(R (R Z4315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4950 u76 76) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1287,(R Z6063 u70 70),Z1287,Z1287⟩,⟨Z2318,(R Z7279 u82 82),Z2318,Z2318⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5224 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1542,Z6458,Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩,⟨⟨Z710,(R (R Z5426 u26 26) u90 90),Z710,Z710⟩,⟨Z1923,(R (R Z6805 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z7798 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3831⟩,⟨⟨Z960,(R Z5728 u112 112),Z960,Z960⟩,⟨Z2134,(R (R Z7085 u24 24) u88 88),Z2134,Z2134⟩,(R u63 Z3128 63),(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,(R Z5849 u112 112),Z1057,Z1057⟩,⟨Z2170,Z7162,Z2170,Z2170⟩,Z3199⟩,⟨⟨(R Z271 u38 38),(R (R Z5009 u76 76) u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1402,Z6147,Z1402,Z1402⟩,⟨Z2361,(R (R Z7409 u24 24) u88 88),Z2361,Z2361⟩,Z3326⟩,⟨⟨(R Z510 u90 90),(R (R Z5329 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1645,Z6587,Z1645,Z1645⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7633,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3654⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1990,(R Z6931 u70 70),Z1990,Z1990⟩,(R u113 Z2943 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4880 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5959,Z1095,Z1095⟩,⟨Z2186,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2186,Z2186⟩,Z3221⟩,⟨⟨(R u79 Z346 79),(R (R Z5088 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z6211 u82 82),Z1480,Z1480⟩,⟨(R u102 Z2394 102),(R (R Z7505 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3437⟩,⟨⟨(R Z587 u44 44),Z5366,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1726 36),Z6659,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2707 49),(R Z7673 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3742⟩,⟨⟨(R u15 Z765 15),(R (R Z5567 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z2035 36),(R Z6973 u70 70),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2997,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4924 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),Z6014,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2238,(R Z7258 u82 82),Z2238,Z2238⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5144 u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1514,(R (R Z6375 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u49 Z2518 49),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3500⟩,⟨⟨Z671,Z5407,Z671,Z671⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u102 Z2787 102),(R Z7754 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3773⟩,⟨⟨Z887,(R (R (R Z5585 u26 26) u90 90) u120 120),Z887,Z887⟩,⟨Z2108,(R Z7023 u70 70),Z2108,Z2108⟩,(R u127 Z3057 127),(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4967 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨Z1364,(R Z6077 u70 70),Z1364,Z1364⟩,⟨Z2328,(R (R Z7285 u44 44) u82 82),Z2328,Z2328⟩,(R u63 Z3266 63)⟩,⟨⟨Z455,(R (R (R Z5233 u26 26) u90 90) u124 124),Z455,Z455⟩,⟨(R Z1549 u90 90),Z6495,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z7548 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3593⟩,⟨⟨(R Z721 u70 70),(R (R Z5430 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 Z1955 102),(R Z6864 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R Z7826 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨Z969,(R Z5739 u112 112),Z969,Z969⟩,⟨Z2142,(R (R Z7089 u24 24) u88 88),Z2142,Z2142⟩,(R u127 Z3153 127),(R Z4680 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4813 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,(R Z5853 u112 112),Z1072,Z1072⟩,⟨Z2174,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2174,Z2174⟩,Z3209⟩,⟨⟨(R u15 Z305 15),(R Z5037 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1412,Z6163,Z1412,Z1412⟩,⟨(R Z2370 u38 38),(R Z7439 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3378⟩,⟨⟨(R u15 Z517 15),(R (R Z5335 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1655,Z6607,Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z7651,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3670⟩,⟨⟨(R u79 Z750 79),(R (R Z5534 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2004,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2004,Z2004⟩,(R u113 Z2953 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4890 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5982,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2203,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2203,Z2203⟩,Z3225⟩,⟨⟨Z375,(R (R Z5103 u26 26) u90 90),Z375,Z375⟩,⟨Z1491,(R Z6227 u82 82),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7511 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),Z5372,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),(R Z6675 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2732 113),(R Z7692 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3749⟩,⟨⟨(R u79 Z786 79),(R (R Z5571 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,(R Z6978 u70 70),Z2039,Z2039⟩,(R (R Z3014 u90 90) u124 124),(R (R Z4199 u26 26) u90 90)⟩⟩,⟨⟨⟨Z149,(R (R (R Z4938 u26 26) u76 76) u90 90),Z149,Z149⟩,⟨(R Z1259 u26 26),Z6026,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7267 u44 44) u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z414 1),(R Z5169 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1528,(R (R Z6387 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u113 Z2527 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨Z689,(R Z5414 u112 112),Z689,Z689⟩,⟨(R Z1894 u38 38),(R (R Z6795 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),(R Z7761 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3814⟩,⟨⟨Z937,(R Z5606 u124 124),Z937,Z937⟩,⟨Z2113,(R (R Z7029 u44 44) u70 70),Z2113,Z2113⟩,(R Z3068 u124 124),(R (R (R Z4411 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1371,(R Z6087 u70 70),Z1371,Z1371⟩,⟨Z2343,(R Z7292 u82 82),Z2343,Z2343⟩,(R u63 Z3270 63)⟩,⟨⟨Z472,(R Z5266 u124 124),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6539,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614⟩,⟨⟨(R u15 Z728 15),Z5493,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1962 102),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7845 u44 44),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3858⟩,⟨⟨(R Z991 u24 24),(R Z5749 u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2146,(R (R Z7094 u24 24) u88 88),Z2146,Z2146⟩,(R u127 Z3166 127),(R Z4718 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4821 u26 26) u90 90),Z35,Z35⟩,⟨Z1081,(R (R Z5864 u112 112) u124 124),Z1081,Z1081⟩,⟨Z2178,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2178,Z2178⟩,Z3213⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z6179 u24 24) u82 82) u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2380,(R (R Z7489 u24 24) u88 88),Z2380,Z2380⟩,Z3395⟩,⟨⟨(R u79 Z550 79),(R (R Z5339 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7658,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,Z3686⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2016,Z2016⟩,Z2961,Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨Z2217,(R Z7229 u82 82),Z2217,Z2217⟩,Z3229⟩,⟨⟨(R Z379 u24 24),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1499,(R (R Z6295 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3467⟩,⟨⟨(R u79 Z646 79),Z5396,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),Z6695,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),(R Z7707 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2049 36),(R Z7003 u70 70),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3018,Z4270⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4945 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1282 u90 90),(R (R (R Z6046 u24 24) u70 70) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z7272 u82 82),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5187 u112 112) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,Z6411,Z1535,Z1535⟩,⟨(R u113 Z2531 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩,⟨⟨Z695,(R (R Z5418 u26 26) u90 90),Z695,Z695⟩,⟨(R u102 Z1900 102),(R (R Z6799 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),(R Z7777 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3827⟩,⟨⟨Z949,(R (R Z5648 u112 112) u124 124),Z949,Z949⟩,⟨Z2122,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2122,Z2122⟩,(R (R Z3095 u44 44) u52 52),(R (R (R Z4416 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R Z6115 u24 24) u88 88),Z1389,Z1389⟩,⟨Z2348,Z7336,Z2348,Z2348⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z484 u26 26),(R (R Z5313 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6555,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z7559 u24 24) u44 44) u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3619⟩,⟨⟨(R u15 Z734 15),(R (R Z5514 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z6910 u70 70) u82 82),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,(R (R Z2885 u24 24) u52 52),Z3864⟩,⟨⟨(R u116 Z1016 116),(R Z5828 u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2156,Z7131,Z2156,Z2156⟩,Z3185,(R (R Z4748 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4780 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z5843 u112 112),Z1051,Z1051⟩,⟨Z2167,Z7154,Z2167,Z2167⟩,Z3196⟩,⟨⟨Z268,(R (R Z4989 u76 76) u124 124),Z268,Z268⟩,⟨Z1399,Z6135,Z1399,Z1399⟩,⟨Z2355,(R (R Z7401 u24 24) u88 88),Z2355,Z2355⟩,Z3323⟩,⟨⟨(R Z507 u76 76),Z5326,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1630 u24 24),Z6579,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z7592 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u79 Z742 79),(R (R Z5520 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R (R Z6916 u70 70) u82 82),Z1977,Z1977⟩,(R u49 Z2932 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4845 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z5954 u70 70),Z1086,Z1086⟩,⟨Z2183,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2183,Z2183⟩,Z3218⟩,⟨⟨(R u79 Z341 79),Z5081,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,(R Z6199 u82 82),Z1471,Z1471⟩,⟨(R u102 Z2391 102),(R (R Z7502 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3418⟩,⟨⟨(R Z562 u76 76),(R Z5350 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6647,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7668 u44 44),Z2700,Z2700⟩,Z3716⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2028,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2028,Z2028⟩,Z2979,(R (R (R Z4065 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4919 u76 76) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z6007,Z1168,Z1168⟩,⟨Z2230,(R (R Z7252 u44 44) u82 82),Z2230,Z2230⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5125 u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1508,(R (R Z6363 u24 24) u88 88),Z1508,Z1508⟩,⟨(R Z2479 u44 44),(R (R Z7523 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3495⟩,⟨⟨(R u79 Z658 79),Z5402,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1822 36),(R (R Z6726 u44 44) u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2768,(R Z7726 u44 44),Z2768,Z2768⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R (R Z7017 u44 44) u70 70),Z2104,Z2104⟩,(R u63 Z3036 63),(R (R Z4371 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4951 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1341,(R Z6067 u70 70),Z1341,Z1341⟩,⟨Z2319,(R Z7281 u82 82),Z2319,Z2319⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5228 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1546,(R Z6474 u44 44),Z1546,Z1546⟩,⟨(R u113 Z2538 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨Z716,(R (R (R Z5427 u26 26) u90 90) u112 112),Z716,Z716⟩,⟨(R u102 Z1951 102),(R Z6813 u44 44),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2846 127),(R Z7808 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩,⟨⟨Z961,(R Z5729 u120 120),Z961,Z961⟩,⟨Z2135,(R (R Z7086 u24 24) u88 88),Z2135,Z2135⟩,(R u63 Z3140 63),(R Z4658 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4795 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z5850 u120 120) u124 124),Z1063,Z1063⟩,⟨Z2171,(R Z7163 u44 44),Z2171,Z2171⟩,Z3200⟩,⟨⟨(R Z272 u38 38),(R (R Z5010 u76 76) u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1403,(R Z6150 u44 44),Z1403,Z1403⟩,⟨Z2364,Z7424,Z2364,Z2364⟩,Z3372⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5332 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1648,Z6595,Z1648,Z1648⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7644,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3661⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1998,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1998,Z1998⟩,(R u113 Z2946 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4885 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R Z5962 u82 82),Z1096,Z1096⟩,⟨Z2187,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2187,Z2187⟩,Z3222⟩,⟨⟨Z353,Z5091,Z353,Z353⟩,⟨Z1481,(R (R Z6214 u44 44) u82 82),Z1481,Z1481⟩,⟨(R Z2397 u112 112),(R (R (R Z7507 u24 24) u44 44) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3439⟩,⟨⟨(R Z588 u44 44),(R Z5369 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1737 u38 38),Z6667,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z7678 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3745⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z2036 36),(R Z6975 u70 70),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3008,Z4158⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4926 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),Z6015,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2240,(R (R Z7260 u44 44) u82 82),Z2240,Z2240⟩,(R u63 Z3244 63)⟩,⟨⟨Z406,(R Z5145 u120 120),Z406,Z406⟩,⟨Z1515,(R (R (R Z6382 u24 24) u44 44) u88 88),Z1515,Z1515⟩,⟨(R u49 Z2524 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3510⟩,⟨⟨Z676,(R Z5408 u112 112),Z676,Z676⟩,⟨Z1871,(R (R Z6759 u44 44) u82 82),Z1871,Z1871⟩,⟨(R u102 Z2789 102),Z7755,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3774⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5586 u26 26) u90 90) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2109,(R Z7025 u70 70),Z2109,Z2109⟩,(R u127 Z3061 127),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1366,(R Z6079 u70 70),Z1366,Z1366⟩,⟨Z2338,(R (R Z7286 u44 44) u82 82),Z2338,Z2338⟩,(R u63 Z3267 63)⟩,⟨⟨Z459,(R (R Z5234 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1551 u90 90),Z6503,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z7550 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3595⟩,⟨⟨(R Z722 u70 70),Z5456,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u102 Z1956 102),(R Z6876 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z7833 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩,⟨⟨Z970,(R Z5740 u120 120),Z970,Z970⟩,⟨Z2143,(R (R (R Z7090 u24 24) u44 44) u88 88),Z2143,Z2143⟩,(R u127 Z3154 127),(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4814 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,(R (R Z5857 u112 112) u120 120),Z1074,Z1074⟩,⟨Z2175,(R Z7181 u82 82),Z2175,Z2175⟩,Z3210⟩,⟨⟨(R u15 Z308 15),(R Z5041 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,Z6166,Z1413,Z1413⟩,⟨(R Z2372 u38 38),(R Z7448 u44 44),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3380⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1656 u88 88),(R Z6610 u44 44),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z7652,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩,⟨⟨(R u79 Z751 79),(R (R Z5535 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2009,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2009,Z2009⟩,(R u113 Z2955 113),Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4894 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5990,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2204,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2204,Z2204⟩,Z3226⟩,⟨⟨(R Z376 u24 24),(R (R Z5104 u26 26) u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1495,(R (R Z6238 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7514 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),Z5390,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1770 36),(R Z6682 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2733 113),Z7695,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3756⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2040,(R Z6985 u70 70),Z2040,Z2040⟩,(R (R Z3015 u90 90) u124 124),(R (R Z4257 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4939 u76 76),Z158,Z158⟩,⟨(R Z1260 u26 26),(R Z6031 u70 70),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z7268 u82 82),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),(R Z5174 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1529,(R (R Z6394 u24 24) u88 88),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨Z690,(R (R Z5415 u120 120) u124 124),Z690,Z690⟩,⟨(R Z1896 u38 38),(R (R Z6796 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u120 120),(R Z7762 u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3817⟩,⟨⟨Z940,Z5637,Z940,Z940⟩,⟨Z2115,(R (R Z7030 u44 44) u70 70),Z2115,Z2115⟩,Z3075,(R (R (R Z4413 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z6095 u70 70),Z1375,Z1375⟩,⟨Z2344,(R (R Z7308 u24 24) u88 88),Z2344,Z2344⟩,(R u63 Z3271 63)⟩,⟨⟨Z481,(R Z5288 u112 112),Z481,Z481⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6543,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3616⟩,⟨⟨(R u15 Z730 15),(R Z5495 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1964 102),(R Z6894 u70 70),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R (R Z2882 u24 24) u52 52),Z3860⟩,⟨⟨Z1004,(R Z5751 u120 120),Z1004,Z1004⟩,⟨Z2153,(R Z7113 u44 44),Z2153,Z2153⟩,Z3175,(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5865 u112 112),Z1082,Z1082⟩,⟨Z2179,(R Z7195 u82 82),Z2179,Z2179⟩,Z3214⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6186 u82 82),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2381,(R (R Z7491 u24 24) u88 88),Z2381,Z2381⟩,Z3397⟩,⟨⟨(R u79 Z551 79),Z5341,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6631,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7660,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3697⟩,⟨⟨Z758,(R (R (R Z5539 u26 26) u90 90) u120 120),Z758,Z758⟩,⟨Z2022,(R (R (R Z6953 u24 24) u70 70) u88 88),Z2022,Z2022⟩,Z2965,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4908 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),Z5999,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2218,(R Z7231 u82 82),Z2218,Z2218⟩,(R u63 Z3232 63)⟩,⟨⟨Z386,(R (R (R Z5112 u26 26) u90 90) u120 120),Z386,Z386⟩,⟨Z1500,Z6311,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7518 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),Z5397,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z6713 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z7714,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2050,(R (R Z7004 u44 44) u70 70),Z2050,Z2050⟩,(R u63 Z3019 63),Z4282⟩⟩,⟨⟨⟨Z173,(R Z4946 u76 76),Z173,Z173⟩,⟨(R Z1283 u90 90),(R (R (R Z6047 u24 24) u70 70) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R Z7273 u44 44) u82 82),Z2295,Z2295⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5194 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,Z6423,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3559⟩,⟨⟨Z703,(R (R Z5419 u26 26) u90 90),Z703,Z703⟩,⟨(R u102 Z1901 102),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z7787 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3828⟩,⟨⟨Z950,(R Z5689 u112 112),Z950,Z950⟩,⟨Z2125,(R (R Z7068 u24 24) u88 88),Z2125,Z2125⟩,(R (R Z3096 u44 44) u52 52),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4980 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1390,Z6122,Z1390,Z1390⟩,⟨Z2349,(R Z7357 u44 44),Z2349,Z2349⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z485 u26 26),Z5316,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R (R (R Z7560 u24 24) u44 44) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3620⟩,⟨⟨(R u15 Z735 15),(R (R Z5516 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z6911 u70 70) u82 82),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,Z2912,Z3866⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5832 u112 112) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2163,(R Z7132 u44 44),Z2163,Z2163⟩,Z3188,(R Z4750 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23657 ok23657)
