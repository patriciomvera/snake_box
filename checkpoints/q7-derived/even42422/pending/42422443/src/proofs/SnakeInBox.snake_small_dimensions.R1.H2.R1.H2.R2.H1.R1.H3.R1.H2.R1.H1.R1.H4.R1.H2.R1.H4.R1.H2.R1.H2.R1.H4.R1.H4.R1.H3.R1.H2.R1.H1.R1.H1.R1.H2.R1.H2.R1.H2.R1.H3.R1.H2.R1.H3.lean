import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 7231925408891845099558) (lf 57349)) (node (lf 10994736874783047434250) (lf 8265006115321614434320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929465358) (lf 1080966172667117626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 111057654505546) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476885643) (lf 3473789) (lf 936859778536783920) (lf 11476885643)) (node (lf 7852204083) (lf 1008908577555300376) (lf 7852204083) (lf 7852204083)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 8117396131735627300876) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 783718705078321192) (lf 9002947957855609290808) (lf 46731190542357)) (node (lf 138001394393267) (lf 1080969471201902620) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 105015977410596) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 7231925398996240449556) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564823) (lf 963886881576763476) (lf 9003002014245277368400) (lf 1564823)) (node (lf 1026937276495052932) (lf 9298167911833444024360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 1004413779524010034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 97859890708516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3277145) (lf 936839988938145830) (lf 1204363)) (node (lf 15839084684) (lf 8265096187314162008080) (lf 15839084684) (lf 15839084684)) (node (lf 53331750412365) (lf 1135012667535753280) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 115455701016658) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 828760194950823986) (lf 3154255887)) (node (lf 7852040213) (lf 131948912148504) (lf 7852040213) (lf 7852040213)) (node (lf 121510330785989) (lf 860285394758287372) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 9002893890470824935436) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 954858789453594670) (lf 8707773033276978577468) (lf 14429642899)) (node (lf 68723839311931) (lf 1080980466318344220) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 129749620613156) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 7453331363877431509012) (lf 1007727) (lf 1007727))) (node (node (lf 15101075617) (lf 783705503086870544) (lf 15101075617) (lf 15101075617)) (node (lf 860231) (lf 8043645202929371578414) (lf 860231) (lf 860231)) (node (lf 8929278100447367282850) (lf 936852082962071612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 97863514603556) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 7453367404769078444074) (lf 10000375941)) (node (lf 1071961176664260774) (lf 113254932381720) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223377) (lf 9298167925027583557696) (lf 6510223377) (lf 6510223377)) (node (lf 70926084153393) (lf 7453151215494289850380) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10035244966473436872716) (lf 10939367448) (lf 909824988243640370) (lf 10035244966473436872716)) (node (lf 100617327796375) (lf 1135030259721961496) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1098955282677751820) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 9003074034455920082956) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 102265520750650) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 516151) (lf 7822203205952626606120) (lf 516151) (lf 516151)) (node (lf 139103053766869) (lf 1004410480452206634) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 909808495569223700) (lf 2023615) (lf 2023615))) (node (node (lf 56628540153895) (lf 954842291477118992) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 9298113871936450363438) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 1004423676336767044) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 936856480001851428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585991) (lf 3408241) (lf 990893079265738800) (lf 11342585991)) (node (lf 11216124826914795094032) (lf 1134999473395925016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033618214931) (lf 1008926169741606988) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 828739301008605196) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 138551552344088) (lf 9002857885863061717048) (lf 5570207763)) (node (lf 35737953443865) (lf 864791188308672540) (lf 35737953443865) (lf 35737953443865)) (node (lf 696345) (lf 1004411578487455764) (lf 696345) (lf 696345)) (node (lf 68727329366109) (lf 7674593213570546450452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 1080969474624847936) (lf 1062958370959196230) (lf 270351)) (node (lf 1153027620231151776) (lf 954855485617045544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827023) (lf 122609103093808) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 91262686642212) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241189) (lf 8855220860888101011472) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 1135007169977614390) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 1004423676470984774) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 1062963868517138468) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 9002812839971183280166) (lf 90119)) (node (lf 15772016811) (lf 954842291477512208) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 8855392020763685584954) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177963) (lf 1098989367538212938) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3383707) (lf 114356189265968) (lf 1155085)) (node (lf 3422855189) (lf 927847081589604376) (lf 3422855189) (lf 3422855189)) (node (lf 5704933397) (lf 8265123247394833252438) (lf 5704933397) (lf 5704933397)) (node (lf 16980549861) (lf 7231970430594467725324) (lf 16980549861) (lf 16980549861))) (node (node (lf 10000416900) (lf 92369916100648) (lf 9003074058645175894072) (lf 10000416900)) (node (lf 102816351084699) (lf 117653516156956) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 111063492804644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 801722104512135188) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 1008923977362178134) (lf 9003074072938827055186) (lf 2214830105)) (node (lf 47834057990151) (lf 7822239238048180518958) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1004423675128807474) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 108856349163556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1062940778773151782) (lf 1597587)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 8855365002464456196160) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 1062970465587028060) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 846774593460338738) (lf 9731956871)) (node (lf 1499191) (lf 1080977167783411736) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1004411577950584844) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7674755338759085572108) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1080959579020197934) (lf 9002947960054632546364) (lf 963870385950048390)) (node (lf 4362575901) (lf 1080981565829988380) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057741) (lf 1004400584578973734) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457138689183988937637950) (lf 9002857866071852417044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 319523) (lf 79169937670160) (lf 319523) (lf 319523)) (node (lf 860241) (lf 954858784151928878) (lf 860241) (lf 860241)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 882806686598234148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 8707800044979138199594) (lf 2617368583)) (node (lf 35737416622121) (lf 123151744991256) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573265) (lf 981897974504865868) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225344864161882050265136) (lf 9002677717688710758412) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10035389090458612408334) (lf 116553869975576) (lf 8707800049377184710706) (lf 10035389090458612408334)) (node (lf 9076653869361651826838) (lf 92364077334556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 860278798225293332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 801722100888141844) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888187405) (lf 1080966176089964602) (lf 8707854102468317904964) (lf 18143888187405)) (node (lf 1564855) (lf 819747496258879528) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520916) (lf 990885382885965866) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 8117504222524730900500) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338443943) (lf 6420223621556246741008) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 8855446057362144362542) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 1062957277017636932) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 1062957271447273508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92368641507460) (lf 3539313) (lf 936852081955274800) (lf 92368641507460)) (node (lf 3691405331) (lf 954858784151683096) (lf 3691405331) (lf 3691405331)) (node (lf 102158438020455122562727954) (lf 1135030259721961548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 990868890009862156) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 102265520603164) (lf 8117450199120411656248) (lf 12013707411)) (node (lf 12953526441) (lf 864793387331960860) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278219) (lf 936830092729516052) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 801722100888240148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778255) (lf 116553870311459) (lf 936859780147445834) (lf 778255)) (node (lf 614467) (lf 1080956277062467624) (lf 614467) (lf 614467)) (node (lf 123709890896033) (lf 120952655151152) (lf 123709890896033) (lf 123709890896033)) (node (lf 17248952513) (lf 882796790993436708) (lf 17248952513) (lf 17248952513))) (node (node (lf 31339370061861) (lf 7822239221555506102288) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625501773) (lf 8855401025763917086774) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 1062958370959122502) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 129749620686884) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 7674692302657953431590) (lf 1138821)) (node (lf 129205167055019) (lf 1080943082922934288) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 8855446063959214129210) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 1004423677142073424) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797105876965343236) (lf 107212047581200) (lf 120953259130928) (lf 9887797105876965343236)) (node (lf 4094107669) (lf 1008911876090232856) (lf 4094107669) (lf 4094107669)) (node (lf 46734814781461) (lf 8855446081551400173658) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 8707709956493916209164) (lf 2023543) (lf 2023543))) (node (node (lf 14228299908) (lf 1080956280485314600) (lf 882808888037507132) (lf 14228299908)) (node (lf 7010609527555859234970) (lf 138546787221532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 115461539381284) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 7231952420594004721684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 7822257252446690033710) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892547) (lf 1004413779926663224) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 129749620228132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3195229) (lf 6936777505910978658346) (lf 2483134469)) (node (lf 25841409253391) (lf 8855446040869469945872) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 8855392024062220468288) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 134153237332072) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 10938974232) (lf 7674728338052042227762) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 1080980466318344216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 945832893937762316) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753999134904) (lf 8117504218126684389388) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1946378259) (lf 100066497495094) (lf 7674755369545411149892) (lf 1946378259)) (node (lf 12953559227) (lf 1080987063388209180) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 1004410480183771174) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 7748515297854340235284) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 981863889643962384) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 1080959575597350958) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693605) (lf 909834883244310596) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 1098979471933243428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3211625) (lf 936846584397054000) (lf 1237127)) (node (lf 62126769446959) (lf 837761893560287256) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159329751184) (lf 981901273039798348) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507192107217) (lf 882782497342259212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14026940559) (lf 117658683621400) (lf 9003001997752602951730) (lf 14026940559)) (node (lf 3825655849) (lf 864786790262095900) (lf 3825655849) (lf 3825655849)) (node (lf 6510272597) (lf 122605479002132) (lf 6510272597) (lf 6510272597)) (node (lf 16846315707) (lf 891794094777729044) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 9003074065242245660740) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241712) (lf 8264979106917989695528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 101161445556272) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8117513229723985657876) (lf 8658067521) (lf 8658067521))) (node (node (lf 6715398561535624495238) (lf 6715398548333900709904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 864791189114060854) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 1098986069003329604) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 1098987168514752548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885787659) (lf 3309941) (lf 909834881834975280) (lf 2885787659)) (node (lf 837769598262853778) (lf 100060658843672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211795902611) (lf 8855392031758801862734) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 10939367452) (lf 891813888269008952) (lf 12013756563)) (node (lf 32439015923739) (lf 1008908577555300380) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 81370840555540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 909808493555744788) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 123156241842252) (lf 990902975675990090) (lf 1319055)) (node (lf 1663171) (lf 7896161319033439420456) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 134148203995184) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227907) (lf 990883183660941348) (lf 3227907) (lf 3227907))) (node (node (lf 10920940896786848227366) (lf 837748700628860944) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 51132458639373) (lf 7600923351756606799930) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 1004417079669555274) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 765703203097755686) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 8117450189224807006246) (lf 1138823)) (node (lf 15906201741) (lf 8043708236831480463376) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092566125265038) (lf 963875879145537600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 1062972121565462608) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174300680324) (lf 819744752043212816) (lf 134148204068912) (lf 79174300680324)) (node (lf 7852204053) (lf 116553870311448) (lf 7852204053) (lf 7852204053)) (node (lf 7852433477) (lf 666609717040283660) (lf 7852433477) (lf 7852433477)) (node (lf 2023667) (lf 7674728317161321299980) (lf 2023667) (lf 2023667))) (node (node (lf 3691175955) (lf 864786796906020910) (lf 891816087292264508) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 1080977167783411740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 122610311200804) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 8707691946493453205524) (lf 1056879) (lf 1056879))) (node (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 581701) (lf 864786791067549742) (lf 581701) (lf 581701)) (node (lf 1925283) (lf 1004410481660166204) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 882803388063301668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 9002812842170206535722) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 100059182235672) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 666609713886167052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842263877932630150) (lf 107214061027352) (lf 8117459203021131530290) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 1008926169741606936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 76972794044428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17181868216) (lf 990868890815528972) (lf 17181868216) (lf 17181868216))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 8117504248913009967172) (lf 6107389979)) (node (lf 138551351550138) (lf 6862972514117985091624) (lf 138551351550138) (lf 138551351550138)) (node (lf 105180088500219139439820828) (lf 1098983323579875366) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056415) (lf 9002893894868871446548) (lf 2056415) (lf 2056415))) (node (node (lf 30239724216359) (lf 783705503086903312) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 7896161322331974303790) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443613413) (lf 1004417079266902084) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 103361072824356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 846777889042399280) (lf 13355835527)) (node (lf 62125695639569) (lf 954855485616750616) (lf 62125695639569) (lf 62125695639569)) (node (lf 131956429430928) (lf 981902372551442508) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011731837136) (lf 76972793561100) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14027071633) (lf 123158389325848) (lf 7231970454783723536440) (lf 14027071633)) (node (lf 31339772715033) (lf 981880382318559260) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272537) (lf 882810540257738772) (lf 6510272537) (lf 6510272537)) (node (lf 9298289549712696230074) (lf 1098959680723779604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 981890282822516800) (lf 8707800060372300988486) (lf 85837127663780156267462668)) (node (lf 106115557171361) (lf 7896071247040891846696) (lf 106115557171361) (lf 106115557171361)) (node (lf 778319) (lf 107764957872176) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 9003001981259928535060) (lf 2105597) (lf 2105597))) (node (node (lf 8486322024707295297670) (lf 7822203192758487072784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 963870381587398710) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 1004417079401119814) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 1062960569982205988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3219847) (lf 1062957271447273520) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1135007169977434136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 8265123242996786741326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 6936804511016068513804) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 119857706909724) (lf 8707773031077955321912) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 954868679756480540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 93464864047140) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 81370840170516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 981897979403911246) (lf 9003074068540780544074) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 9298122875837170237480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 846770192460890148) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 8265006138411358617658) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 990902975072010314) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 936839987327270950) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 7453286337776762372134) (lf 90117)) (node (lf 10994736881380117200906) (lf 8855301925681393827856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 1135009369000869946) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 1062960575552520266) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624369291) (lf 3506557) (lf 990902974870536240) (lf 13624369291)) (node (lf 4094058533) (lf 1080966172666970136) (lf 4094058533) (lf 4094058533)) (node (lf 6241820755) (lf 8855446078252865290324) (lf 6241820755) (lf 6241820755)) (node (lf 16980549875) (lf 828739304229896204) (lf 16980549875) (lf 16980549875))) (node (node (lf 5704458261) (lf 819747502097350696) (lf 8707854095871248138296) (lf 5704458261)) (node (lf 103916399583387) (lf 1135012667535654940) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 107764957872164) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 7305712375291212873748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564815) (lf 1008922875703066708) (lf 1062963868517335120) (lf 1564815)) (node (lf 1026937276495052932) (lf 9298239969427482083368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 936853737799548978) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 101158828245028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3342681) (lf 9002947947960004640806) (lf 1335435)) (node (lf 129754989936780) (lf 8855391997673941401616) (lf 129754989936780) (lf 129754989936780)) (node (lf 62127843434573) (lf 7822347334334842257472) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 954852740864573456) (lf 8707691962986127622194) (lf 5301739535)) (node (lf 11363464596172407341076) (lf 138546787221528) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134705007206611) (lf 882810539720867852) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 7453376395475658784780) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 8117504244514963456060) (lf 12282159239)) (node (lf 4094124061) (lf 1135023662652096540) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767885) (lf 134153237332004) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007711) (lf 7674692292762348781588) (lf 1007711) (lf 1007711))) (node (node (lf 123158188531856) (lf 819734300642705424) (lf 123158188531856) (lf 123158188531856)) (node (lf 663621) (lf 8265006131814288850990) (lf 663621) (lf 663621)) (node (lf 1876069) (lf 1004418178241675324) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1062947375842476068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 882798992432857130) (lf 13221601413)) (node (lf 1071961176664260750) (lf 116553869918232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965201) (lf 9298239982621621616704) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 7674512144379207122956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389081661512728588) (lf 5100822552) (lf 9002920932959310135346) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 1135039055815114776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 105013292859412) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 747678904554389524) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 945863680867319876) (lf 14698373275)) (node (lf 516143) (lf 8264925063722461151272) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 1004411579963850794) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 8707773011286746021908) (lf 1958111) (lf 1958111))) (node (node (lf 88859811084653856798556166) (lf 1008885487810871312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 8855401021365870575662) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 107764958167108) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 945863679390810148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11342585989) (lf 3457393) (lf 101162049536048) (lf 11342585989)) (node (lf 11216124835161333628944) (lf 837765192095219736) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102158438020456222141603906) (lf 1080983764853276748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 882782497342357516) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 92369915805724) (lf 7305793459875714990136) (lf 5570453523)) (node (lf 106115288719529) (lf 100060658843676) (lf 106115288719529) (lf 106115288719529)) (node (lf 794649) (lf 909808494965243924) (lf 794649) (lf 794649)) (node (lf 68727329366077) (lf 747678908983590932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 1080971125838446656) (lf 1098987168515031110) (lf 778273)) (node (lf 1153027620231119008) (lf 963862685006004264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 114355585286192) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 801731996492808228) (lf 2105569) (lf 2105569))) (node (node (lf 31339370061863) (lf 9297942718657935556624) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132727140421) (lf 7896161326730020814902) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960491) (lf 108864469794886) (lf 7449960491) (lf 7449960491)) (node (lf 3473723) (lf 1098992666072973348) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 6936804525309719674918) (lf 155659)) (node (lf 12550758539) (lf 963849490866470928) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 9298113878533520130106) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 1099000918181838922) (lf 16980484331) (lf 16980484331))) (node (node (lf 42332338626565) (lf 3506559) (lf 1062963868517138480) (lf 42332338626565)) (node (lf 7852154917) (lf 954868679756480536) (lf 7852154917) (lf 7852154917)) (node (lf 51132995625029) (lf 8855446079352376918102) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 7453331359479384997900) (lf 16980549845) (lf 16980549845))) (node (node (lf 14228299922) (lf 963862690173468712) (lf 7305793462074738245692) (lf 14228299922)) (node (lf 138001260109995) (lf 119852807847964) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 111057050353700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 8707664924895688933396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 1080981569252753494) (lf 1098999263142936668) (lf 2214830097)) (node (lf 127008023109831) (lf 8855256906177794457646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 846777891391242296) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 111055640854564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 1098969576328986662) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 8855401004873196158992) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 7896161332227578953792) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 1062972122370768988) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 9002857882564526833714) (lf 11745239183)) (node (lf 31339772796967) (lf 963886874261880856) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 1004413776973873164) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896633) (lf 8117477196528920117260) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825410069) (lf 1135002774548742190) (lf 1062952873401057340) (lf 3825410069)) (node (lf 8389140541) (lf 1135024762163740700) (lf 8389140541) (lf 8389140541)) (node (lf 53332555702301) (lf 1004403883113906214) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 927820693310210064) (lf 352291) (lf 352291)) (node (lf 1477237857751449668) (lf 963865983540887598) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7047258149) (lf 891820484734795844) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 936849882931986468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 828760191729549360) (lf 2617434119)) (node (lf 26941189333009) (lf 131948911755288) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178595473) (lf 1008919572671742028) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991998988336) (lf 747674506507878412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10035389090458612408332) (lf 116559171977240) (lf 9002947954557074407474) (lf 10035389090458612408332)) (node (lf 9076653868811560468630) (lf 1008898681950502940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 765693306889125908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 828743699055018004) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 9003002007648207601732) (lf 33537050976269)) (node (lf 1564847) (lf 7600878305864728363048) (lf 1564847) (lf 1564847)) (node (lf 138553499295962) (lf 97862910623792) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105473) (lf 936830093333495828) (lf 2105473) (lf 2105473))) (node (node (lf 127005875314855) (lf 7084306408210998558736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 9298167915131978907694) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 1062957271447494724) (lf 16040911015) (lf 16040911015)) (node (lf 3178801) (lf 1098986069003108388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11275387012) (lf 3539315) (lf 103361072824368) (lf 11275387012)) (node (lf 7717969971) (lf 1008901980485435416) (lf 7717969971) (lf 7717969971)) (node (lf 102158438020456222074355730) (lf 1135039055815114828) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 76972793659404) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 105564055535644) (lf 882806689014251576) (lf 14161191059)) (node (lf 105565532897448) (lf 102259682131996) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 828743699055116308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 116559171977292) (lf 8707800062571324244042) (lf 86441664369572614215221262)) (node (lf 680003) (lf 1134999473396219944) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 122610311200816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17248821441) (lf 909818389160312868) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727649128485) (lf 8264961079325340647440) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140365) (lf 8855446061760190873654) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 1098987168514957382) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 134148204068900) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 846767996390572070) (lf 1204357)) (node (lf 8633913991695749628042) (lf 1134986279256686608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 9298167921729048674362) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 114362027933776) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797112474035109892) (lf 89619861569552) (lf 1062970465587003440) (lf 9887797112474035109892)) (node (lf 7852236857) (lf 1080969471201902616) (lf 7852236857) (lf 7852236857)) (node (lf 6241820741) (lf 9298240000213807661152) (lf 6241820741) (lf 6241820741)) (node (lf 7986896951) (lf 9002857861673805905932) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 8707746011679214305340) (lf 1237015)) (node (lf 9224227824150620029098) (lf 954876376337989660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 115455096930340) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513899808129212) (lf 7674674278363839266836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 1008926174237950042) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 8264979110216524578862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 936853738202202168) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 134148203610148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 7231925411090868355114) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 9298239956233342550032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223437) (lf 9298113881832055013440) (lf 6510223437) (lf 6510223437)) (node (lf 8855513644349823500462) (lf 134148204068959) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 13086457880) (lf 882803390479368242) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1135023662652096536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 990868890211549196) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134904) (lf 936825695286984716) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1946378251) (lf 927841589735833654) (lf 8117477227315245695044) (lf 1946378251)) (node (lf 139101174472891) (lf 1135030259721961500) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 1004411579695415334) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 8117450179329202356244) (lf 2105535) (lf 2105535))) (node (node (lf 2751766533) (lf 1008885487810838544) (lf 2751766533) (lf 2751766533)) (node (lf 50032947060747) (lf 1135002771931103278) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852564549) (lf 1004413780731969604) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 882808885621522468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3260777) (lf 97863514603568) (lf 1368199)) (node (lf 62125695688721) (lf 864783491727163416) (lf 62125695688721) (lf 62125695688721)) (node (lf 131955422773392) (lf 1008922871206674508) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419347153) (lf 909804095509135372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805715085) (lf 117660831105048) (lf 1062947375842918450) (lf 10805715085)) (node (lf 3825655833) (lf 95662612267036) (lf 3825655833) (lf 3825655833)) (node (lf 712789) (lf 801722103908155412) (lf 712789) (lf 712789)) (node (lf 16846250203) (lf 936830091722522644) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 927848738507571264) (lf 8707773038774536716358) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 864783492532666408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 122607894986800) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 945837292588253204) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322024707362447522) (lf 6862972500923845558288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 7822284278442500816950) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108016365720617126) (lf 1099000917779185732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 936859778536783908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 936856480001851440) (lf 5033271307)) (node (lf 1089973376620322978) (lf 954863182198259736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410819158163) (lf 8043744299713359953998) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 7674647252368028483596) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 5100822556) (lf 9002902921859335503928) (lf 14161240211)) (node (lf 67623924949035) (lf 1080966172666970140) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 1062930883168428052) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 936830091722620948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 131952334995532) (lf 8707854105766852788298) (lf 1564833)) (node (lf 1728707) (lf 8265096200508301541416) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 134155384815664) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3285391) (lf 91266444738596) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786848227364) (lf 7822257235954015617040) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59928551661581) (lf 7822284280641524072506) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 828753594659766310) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 882796793409601574) (lf 1204359)) (node (lf 15906349197) (lf 8265069165716397735952) (lf 15906349197) (lf 15906349197)) (node (lf 8781650092016033906830) (lf 981890277923455040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1098992666073096272) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1099008059235991600) (lf 1171471)) (node (lf 4093943829) (lf 117653516156952) (lf 4093943829) (lf 4093943829)) (node (lf 5704818709) (lf 105012755988492) (lf 5704818709) (lf 5704818709)) (node (lf 2023655) (lf 8117450174931155845132) (lf 2023655) (lf 2023655))) (node (node (lf 3691175943) (lf 878307492130979886) (lf 8707755018878469062716) (lf 3691175943)) (node (lf 1548349) (lf 963886874261880860) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 12818645028) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 9002839851673342902292) (lf 1056863) (lf 1056863))) (node (node (lf 6510092321) (lf 1135039058432458864) (lf 6510092321) (lf 6510092321)) (node (lf 7047012421) (lf 7600923345159537033262) (lf 7047012421) (lf 7047012421)) (node (lf 1990851) (lf 1004411581171810364) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 891810587452260388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3375457) (lf 7231970447087142141994) (lf 1155205)) (node (lf 96218744414351) (lf 102258473926680) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 8265123235300205346880) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 6567707499954620760076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 105564055535640) (lf 891810589734125618) (lf 1187857)) (node (lf 101717107957911) (lf 1080983764853276696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 1062926485121916940) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 936856481612562500) (lf 12550627475)) (node (lf 1564735) (lf 7084333443002902364200) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726917660) (lf 1099000915765919782) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056383) (lf 891794097059708948) (lf 2056383) (lf 2056383))) (node (node (lf 25841275035655) (lf 864770297587531792) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291179273090748661770) (lf 8043735274921919152174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 1098981670956531748) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 882806686598234160) (lf 11208417415)) (node (lf 62126769446929) (lf 963862685005709336) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1008923970718318668) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 1062926485121433612) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 936836693155233932) (lf 131952334995480) (lf 7674692312553558081592) (lf 936836693155233932)) (node (lf 4362543145) (lf 1008901980485435420) (lf 4362543145) (lf 4362543145)) (node (lf 712729) (lf 882786897200971796) (lf 712729) (lf 712729)) (node (lf 2072701) (lf 6567788569145960087572) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 981891934036115520) (lf 9002947965552190685254) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 8265006128515753967656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843423) (lf 107758515421232) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 1062930883168501780) (lf 17249050865) (lf 17249050865))) (node (node (lf 1384489) (lf 7895990169053459496976) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 981884780365316150) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 945870276460675108) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 1098986069003108400) (lf 11476770955)) (node (lf 4094107699) (lf 864793387331960856) (lf 4094107699) (lf 4094107699)) (node (lf 8929188018558074372242) (lf 8855446074954330406990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566579) (lf 7231952416195958210572) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677893651) (lf 123156241842204) (lf 9002920936257845018680) (lf 1677893651)) (node (lf 94905178124558541550600218) (lf 963875879145439260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 12818186276) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 1098959680723877908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 945870277937086544) (lf 1564827)) (node (lf 125358554259650) (lf 8265123222106065813544) (lf 125358554259650) (lf 125358554259650)) (node (lf 876647) (lf 882803389875388466) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 882798990016725028) (lf 3178765) (lf 3178765))) (node (node (lf 32438747488267) (lf 7822284257551779889168) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1004423676739420234) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 91266444820518) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7674647266661679644710) (lf 286725)) (node (lf 12550791339) (lf 9298023783451228373008) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 7896134307331279798330) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 1062960569982378058) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624500363) (lf 3539325) (lf 111057654333488) (lf 13624500363)) (node (lf 4094058517) (lf 1135009369000722456) (lf 4094058517) (lf 4094058517)) (node (lf 5704933445) (lf 9298167936022699835476) (lf 5704933445) (lf 5704933445)) (node (lf 16443662549) (lf 8707691942095406694412) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329093) (lf 837761900606865448) (lf 1062950674377801784) (lf 1946329093)) (node (lf 138001394393259) (lf 113254932774940) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 107758515421220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 7453286327881157722132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 1080980469741125716) (lf 1098992666073170000) (lf 1826959)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 936846585403932722) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 103358119936036) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597579) (lf 3359067) (lf 945847188192903206) (lf 1597579)) (node (lf 129754989936780) (lf 9298113855443775946768) (lf 129754989936780) (lf 129754989936780)) (node (lf 44535523155985) (lf 7896134310629814681664) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 120959097700444) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 963859940119330832) (lf 9002839868166017318962) (lf 5301985295)) (node (lf 11363716799950966112276) (lf 954876376337989656) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510330785941) (lf 882782499154460684) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 7674737324360576057356) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 981880387217866798) (lf 936852083566051388) (lf 14429642887)) (node (lf 8389107771) (lf 981902372551442460) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 122606686961702) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 8117414150532183326740) (lf 974959) (lf 974959))) (node (node (lf 1335331) (lf 837748699420622864) (lf 1335331) (lf 1335331)) (node (lf 7047094341) (lf 8855301942174068244526) (lf 7047094341) (lf 7047094341)) (node (lf 7315726437) (lf 990895278490615868) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1098976173398310948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 909820590197129258) (lf 13221666949)) (node (lf 1071961176664227982) (lf 117653515763736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 954876376337989708) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 666609717644263436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10035389090457605750796) (lf 13086851096) (lf 8117504239017405317170) (lf 10035389090457605750796)) (node (lf 9076653869361651925158) (lf 783718697226534940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 81370236092436) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 765693303332306964) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983751221386) (lf 963877535123947578) (lf 9002956971651933814852) (lf 981886983751221386)) (node (lf 1581247) (lf 8855220874082240544808) (lf 1581247) (lf 1581247)) (node (lf 1135030266232520916) (lf 1004413778987139114) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958079) (lf 9002920916466635718676) (lf 1958079) (lf 1958079))) (node (node (lf 100617059377319) (lf 1080943082922541072) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 8265123225404600696878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 107759119622212) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 990899676335603748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368641507460) (lf 3482023) (lf 882808885621522480) (lf 92368641507460)) (node (lf 1466419) (lf 864786790262095896) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1135026961187029068) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111830139851395719213236274) (lf 909804095509233676) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10134659219) (lf 95668450738204) (lf 7453367412465659838520) (lf 10134659219)) (node (lf 12953526455) (lf 954863182198259740) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634328) (lf 1004413777510744084) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68726792364093) (lf 6936741465019331723284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 1135012670153392192) (lf 9003074066341757288518) (lf 221199)) (node (lf 565315) (lf 981877083783921704) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 115455096930352) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105537) (lf 828753594659684388) (lf 2105537) (lf 2105537))) (node (node (lf 57727649128487) (lf 7084369458605781860368) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 108858631249990) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 115455700910116) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 828753597881057318) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 981863889644388368) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967695) (lf 8265105217603160948794) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 945870277333106768) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 95668450910254) (lf 1098992666072973360) (lf 42333143965709)) (node (lf 7852154901) (lf 963875879145439256) (lf 7852154901) (lf 7852154901)) (node (lf 64327672045651) (lf 9298167937122211463254) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547861) (lf 7674692288364302270476) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558232961156) (lf 981877088682983464) (lf 7453367414664683094076) (lf 116558232961156)) (node (lf 138001260109979) (lf 123151745384476) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 9002812830075578630164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 9003074078436385194076) (lf 4362346525)) (node (lf 1035945575865442498) (lf 7084387489496965791790) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 882806688410271800) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 114354578391076) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3539291) (lf 846770192460939306) (lf 1089541)) (node (lf 26941189349391) (lf 9298122862643030704144) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 8043735284817523802176) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1099000919389798492) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 7305793456577180106802) (lf 13892722831)) (node (lf 30239992635415) (lf 981901273039798296) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 936825694683004940) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985273) (lf 909804097522712588) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330428900450345598996) (lf 837769597188259894) (lf 7674737355146901635140) (lf 10330428900450345598996)) (node (lf 68723839311901) (lf 1008926169741606940) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057693) (lf 860290894061338662) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 7453367392674450538516) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 954842291477086224) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 981880382318805038) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 1004411581708681284) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 101162049536036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 846774590507466800) (lf 4765048839)) (node (lf 62125695688745) (lf 138546786828312) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 1080977167783411788) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991730552880) (lf 76969035464716) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956877) (lf 116553870237720) (lf 9002956961756329164850) (lf 9731956877)) (node (lf 1515577) (lf 1080956277062172700) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1004396185324437524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 846758097832935444) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 105564055633984) (lf 1062957271447568452) (lf 51129237020685)) (node (lf 1581121) (lf 8855256902879259574312) (lf 1581121) (lf 1581121)) (node (lf 138553297944788) (lf 122607492284464) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067569) (lf 8707800032884510294036) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005875364007) (lf 756683907336044560) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 9298239972726016966702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 1062972120760156228) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 936857579513495588) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11275468934) (lf 3178869) (lf 1062952873400696880) (lf 11275468934)) (node (lf 7718002739) (lf 1080959575597105176) (lf 7718002739) (lf 7718002739)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1062926485121531916) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 107215269134364) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 1531963) (lf 954865381221548060) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 990873288258060308) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 846758097833033748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 117658683621452) (lf 945866979402203210) (lf 1319067)) (node (lf 1614019) (lf 8265069178910537269288) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 129749620613168) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 936839987327189028) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999397) (lf 8855256889685120040976) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1099000917913403462) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 1099008059235991588) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 7453367402570055188518) (lf 1335429)) (node (lf 12684976269) (lf 7822347307946563190800) (lf 12684976269) (lf 12684976269)) (node (lf 8191291231262545068174) (lf 927847081589702720) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 114356189388880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 756694357259911184) (lf 1098999263142838320) (lf 9731940491)) (node (lf 3825508373) (lf 1135012667535654936) (lf 3825508373) (lf 3825508373)) (node (lf 7852499029) (lf 107764958093380) (lf 7852499029) (lf 7852499029)) (node (lf 7986798647) (lf 7305793435686459179020) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 819750800632234030) (lf 9002893916859104002108) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 963883575726948380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 122609640030244) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 8117396136133673811988) (lf 1056891) (lf 1056891))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 8855274920576303972398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 882810542942093372) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 828760191729549348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 7674647268860702900266) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 92361661317144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965261) (lf 8043744292016778559552) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1099008059235991647) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 92369915805720) (lf 8707746006181656166450) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1008923970718318616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 1004423672578670604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510779576) (lf 8707800028486463782924) (lf 16510779576) (lf 16510779576))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 909834883848290372) (lf 3959660571)) (node (lf 16980091067) (lf 1135039055815114780) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 1004413778718703654) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 882786897804951572) (lf 2056439) (lf 2056439))) (node (node (lf 10773348921001831055364) (lf 1080943082922508304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 7822347324439237607470) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564517) (lf 936856487451033668) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 909830483788398628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1062947375842476080) (lf 1630343)) (node (lf 35737416572945) (lf 92364077334552) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069898670224) (lf 1080980466318344268) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140753663541484) (lf 936825693676011532) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14026940557) (lf 119859854393368) (lf 1098976173398753330) (lf 14026940557)) (node (lf 35737953558569) (lf 954858784151683100) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839167513) (lf 828743701672427540) (lf 5839167513) (lf 5839167513)) (node (lf 16846250171) (lf 81370840072212) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 954870336271843392) (lf 8117504250012521594950) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 7600923341861002149928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778331) (lf 103360468844592) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 9002956945263654748180) (lf 8657969217) (lf 8657969217))) (node (node (lf 8486285992611741450374) (lf 7084333429808762830864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 8855301946572114755638) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047258153) (lf 1004413780866187334) (lf 7047258153) (lf 7047258153)) (node (lf 3359031) (lf 990902974870536228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033517067) (lf 3449251) (lf 990899676335603760) (lf 5033517067)) (node (lf 1089971177395601554) (lf 1008906378532012056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410953375891) (lf 8265105228598277226574) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 801717706465624076) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 113260637044764) (lf 8117477220718175928376) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 1135009369000722460) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 1062972117538930708) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 945837291111579668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826977) (lf 138549404860492) (lf 1062960569982451786) (lf 1826977)) (node (lf 1613893) (lf 8855392010868080934952) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 828760194346844210) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1062940778772611108) (lf 3293443) (lf 3293443))) (node (node (lf 12416524455) (lf 8855274904083629555728) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 7896071256936496496698) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 846767993437683750) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 891803992664358950) (lf 1335431)) (node (lf 12617859212) (lf 8855364976076177129488) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 1008911876090331200) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 990907373118521426) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 864780748316999696) (lf 6936804531906789441586) (lf 1140973579)) (node (lf 7852236837) (lf 119852807847960) (lf 7852236837) (lf 7852236837)) (node (lf 7852433429) (lf 76972189581324) (lf 7852433429) (lf 7852433429)) (node (lf 2023639) (lf 882782499758440460) (lf 2023639) (lf 2023639))) (node (node (lf 5838921751) (lf 95668450983982) (lf 7674755365147364638780) (lf 5838921751)) (node (lf 4362575931) (lf 981901273039798300) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605901) (lf 6980100132) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056831) (lf 7231970434992514236436) (lf 1056831) (lf 1056831))) (node (node (lf 12953329809) (lf 79166716444688) (lf 12953329809) (lf 12953329809)) (node (lf 663623) (lf 7822284274044454305838) (lf 663623) (lf 663623)) (node (lf 1990819) (lf 1004413780195098684) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 909824986230177828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3408225) (lf 8117414162626811232298) (lf 1220741)) (node (lf 131403384971431) (lf 105557411463192) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418129) (lf 9298140903429819285568) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695729) (lf 6789068428839538032652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 107215269134360) (lf 9002902918560800620594) (lf 26939175854093)) (node (lf 135802102669491) (lf 1135026961187029016) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1062972117002059788) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 1062926485121990668) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 8707800059272789360708) (lf 14698111123)) (node (lf 532543) (lf 783718699239850024) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 882810541734133802) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663))) (node (node (lf 56628003282983) (lf 79169937702928) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233316286277107722) (lf 8265096203806836424750) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 891820483057057828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 909828284765110320) (lf 13355901063)) (node (lf 11215908654132681310224) (lf 1008898681950502936) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 63228026200147) (lf 1080981565829988428) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663525072) (lf 747674510937079820) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1204243) (lf 131954482479128) (lf 846777891995222072) (lf 1204243)) (node (lf 4362543129) (lf 1080959575597105180) (lf 4362543129) (lf 4362543129)) (node (lf 794709) (lf 1004410478975811604) (lf 794709) (lf 794709)) (node (lf 68727732084845) (lf 6936723450620822208532) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 1008911880586788928) (lf 990900776652734534) (lf 270363)) (node (lf 1153027620231151800) (lf 8855301938875533361192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827035) (lf 122608834625584) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 1098959680724336660) (lf 17249050849) (lf 17249050849))) (node (node (lf 26940786663461) (lf 8043564121643404345360) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625469003) (lf 1008906378532192310) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255283307) (lf 1004418178912763974) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 990906273405468708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 936857579513495600) (lf 13624254603)) (node (lf 3825623077) (lf 102259682131992) (lf 3825623077) (lf 3825623077)) (node (lf 8929206032956583854226) (lf 8265105231896812109908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566565) (lf 7453313345080875483148) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946329107) (lf 131952334995484) (lf 8117504242315940200504) (lf 1946329107)) (node (lf 103916399648939) (lf 981890277923356700) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 6375735332) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 6789203541226405904404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 990906274210873424) (lf 1826971)) (node (lf 116561454579844) (lf 8855419032465845207080) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 936842186350477348) (lf 3244301) (lf 3244301))) (node (node (lf 58827831894059) (lf 7896071233846752313360) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 9298023806540972556346) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 111057654333503) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 1062940778772693030) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 801732000116785190) (lf 548869)) (node (lf 11745452171) (lf 927820693310636048) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 8265096210403906191418) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 1062972121162809418) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 1062960569982206000) (lf 7453250302387237781643)) (node (lf 7852236851) (lf 105558217064472) (lf 7852236851) (lf 7852236851)) (node (lf 7852433491) (lf 9298239993616737894484) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 9002839847275296391180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704491029) (lf 864783498371137576) (lf 1098979471933636664) (lf 5704491029)) (node (lf 138001394393243) (lf 116553870311452) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191345281055680184474) (lf 122608834625572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 7674647256766074994708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 9003074071839315427408) (lf 8191210140627507527822)) (node (lf 5839118407) (lf 819750794793762862) (lf 5839118407) (lf 5839118407)) (node (lf 1990885) (lf 990889780932476978) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 107756703318052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3391835) (lf 990883184466690086) (lf 1335443)) (node (lf 15839232140) (lf 8043744265628499492880) (lf 15839232140) (lf 15839232140)) (node (lf 6510223439) (lf 8265069192104676802624) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 120953259155548) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 7231970451485188653106) (lf 9731956875)) (node (lf 11363716799950965997588) (lf 1008919572671741976) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134704470319301) (lf 1004410478438940684) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 891789699013197836) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 8707800054874742849596) (lf 14429905047)) (node (lf 68723570860061) (lf 1008923970718318620) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 860285396503117862) (lf 53332555767837) (lf 53332555767837)) (node (lf 909407) (lf 846758100785922068) (lf 909407) (lf 909407))) (node (node (lf 303139) (lf 864770297587499024) (lf 303139) (lf 303139)) (node (lf 860229) (lf 9298023799943902789678) (lf 860229) (lf 860229)) (node (lf 7852597349) (lf 105015977771068) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 846777889042399268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3162467) (lf 936842187961401386) (lf 1105927)) (node (lf 8781505959233624260750) (lf 119852807454744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 963883575726948428) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991999184944) (lf 8707529812508821061644) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907429036952849072140) (lf 113262784528408) (lf 936846586007912498) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 864783491727163420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 122605478903828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 81367081975828) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 990899677141106756) (lf 15944730714125)) (node (lf 1564859) (lf 7084369471799921393704) (lf 1564859) (lf 1564859)) (node (lf 123160135155924) (lf 936842187357421610) (lf 123160135155924) (lf 123160135155924)) (node (lf 1827007) (lf 7748569341049868779540) (lf 1827007) (lf 1827007))) (node (node (lf 96218610196615) (lf 1134986279256293392) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 8855419035764380090414) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 122608700686404) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 107759119400996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9664774276) (lf 3506545) (lf 909830483788398640) (lf 9664774276)) (node (lf 3959873587) (lf 95662612267032) (lf 3959873587) (lf 3959873587)) (node (lf 102158438002440724053245970) (lf 1080987063388209228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 936825693676109836) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 100066497314844) (lf 7674728341350577111096) (lf 10403094675)) (node (lf 12416639145) (lf 1008906378532012060) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 936853735786283028) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 7674611227969055965204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 1135014321366990912) (lf 8117504252211544850506) (lf 188431)) (node (lf 581699) (lf 1008898681950797864) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 122609640030256) (lf 141302345474257) (lf 141302345474257)) (node (lf 17248952545) (lf 846767993437601828) (lf 17248952545) (lf 17248952545))) (node (node (lf 57728185999399) (lf 819734302119346192) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 8855392018564662329398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 122608834904134) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 120953259130916) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7305757421183091310630) (lf 1106053)) (node (lf 15771984011) (lf 1008885487811264528) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717255) (lf 8855401027962940342330) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177957) (lf 990906273606893648) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887580933094851559428) (lf 102265520676922) (lf 1098993765584617520) (lf 9887580933094851559428)) (node (lf 4094107685) (lf 981890277923356696) (lf 4094107685) (lf 4094107685)) (node (lf 64327135158341) (lf 9298239994716249522262) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 846753702739410956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558232961156) (lf 1008898686447255592) (lf 7674728343549600366652) (lf 116558232961156)) (node (lf 138001260044443) (lf 131948912148508) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 114355585286180) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 6936804515414115024916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 1135024764781297750) (lf 1099008059235991656) (lf 6509830173)) (node (lf 963883583311200390) (lf 837765193303277614) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 1004411580903374904) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 6979715108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 936842186350526506) (lf 1409392645)) (node (lf 26941189316623) (lf 8265123208911926280208) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 129749620686943) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 7453367409167124955186) (lf 11745222795)) (node (lf 65424633258023) (lf 1008922871206674456) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 1004417075508805644) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181884660) (lf 8707773006888699510796) (lf 17181884660) (lf 17181884660))) (node (node (lf 1269787) (lf 864791194952532022) (lf 891820485338775620) (lf 1269787)) (node (lf 8389107741) (lf 1135026961187029020) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556749) (lf 882796792805621798) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 7674728321559367811092) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 963849490866044944) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 1008901980485681198) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693637) (lf 909834889686761540) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 1062950674377408548) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3178857) (lf 882803388063301680) (lf 1171591)) (node (lf 35737416622097) (lf 783718697226534936) (lf 35737416622097) (lf 35737416622097)) (node (lf 131956429430990) (lf 963886874261880908) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279994892218925104) (lf 846753699786424332) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059469) (lf 116561319460888) (lf 990889781536456754) (lf 114908697059469)) (node (lf 4362543159) (lf 837765192095219740) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 81370236190740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 107215269232704) (lf 1098986069003403332) (lf 51131384569869)) (node (lf 96716463925156082222497824) (lf 837761894768394280) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138553499295956) (lf 105015708942384) (lf 138553499295956) (lf 138553499295956)) (node (lf 8658067553) (lf 9002947938064399990804) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875298439) (lf 7822176171160722800656) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388921925) (lf 837769591349788726) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1098986074036666436) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 108858631045156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11275468932) (lf 3277173) (lf 891820483057057840) (lf 11275468932)) (node (lf 133603213631667) (lf 1135002771930857496) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 8265096221399022469198) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 6936777489418304241676) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 5100560412) (lf 7674737348549831868472) (lf 14161207443)) (node (lf 33539064487979) (lf 963872580610506780) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 882786895388868628) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319063) (lf 117660831105100) (lf 8707809069770579001418) (lf 1319063)) (node (lf 1630403) (lf 8855364989270316662824) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 129757338239024) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 945847186716147748) (lf 3219847) (lf 3219847))) (node (node (lf 57728186064937) (lf 7084387473004291375120) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625468997) (lf 864793388137316410) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 936859779543466058) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 7674611237864660615206) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 7674728331454972461094) (lf 1597573)) (node (lf 15906349227) (lf 7896134284241535614992) (lf 15906349227) (lf 15906349227)) (node (lf 8781650092566125297806) (lf 954868679756578880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1062963868517261392) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 129749620686896) (lf 9731940485)) (node (lf 7852204069) (lf 113254932774936) (lf 7852204069) (lf 7852204069)) (node (lf 6241820693) (lf 860268902083624972) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 837765199141748782) (lf 7674737350748855124028) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1008919572671741980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 120952655151140) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 828743702276407316) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 1080987066810892384) (lf 4362346513) (lf 4362346513)) (node (lf 5436399685) (lf 9297996778346138517550) (lf 5436399685) (lf 5436399685)) (node (lf 1925315) (lf 882808887433527356) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 846774590507466788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 801734199140040746) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 95660598853656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448785) (lf 8265105220901695832128) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 666609713080860684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 95668450738200) (lf 9002893911361545863218) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 1080981565829988376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 105012756545548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181884600) (lf 9002947933666353479692) (lf 17181884600) (lf 17181884600))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 8707773037675025088580) (lf 6107144219)) (node (lf 16980123837) (lf 6715398561528040243240) (lf 16980123837) (lf 16980123837)) (node (lf 105181121531399715726983244) (lf 1004418176765280294) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056431) (lf 8707745989688981749780) (lf 2056431) (lf 2056431))) (node (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918146) (lf 8855364992568851546158) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6778560549) (lf 936856481008582724) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 936852081955274788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1098976173398310960) (lf 11208351879)) (node (lf 62126769446953) (lf 927833887449874456) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 1135023662652096588) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990160) (lf 990868890009763852) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114909770817677) (lf 123156241842200) (lf 9003074055346641010738) (lf 114909770817677)) (node (lf 35737953558553) (lf 963865983540641820) (lf 35737953558553) (lf 35737953558553)) (node (lf 794711) (lf 1004406080929234964) (lf 794711) (lf 794711)) (node (lf 16846119099) (lf 1062930883167944724) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 963877535526600768) (lf 936857581124190278) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 7822284270745919422504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778327) (lf 122608163455024) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 990873288862040084) (lf 8657838145) (lf 8657838145))) (node (node (lf 8486322021408760414342) (lf 783705505100316688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 954863182198439990) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161833) (lf 936857586962661446) (lf 7584161833) (lf 7584161833)) (node (lf 3408183) (lf 111057654333476) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597722763) (lf 3187075) (lf 107759119401008) (lf 9597722763)) (node (lf 1089973376418857106) (lf 1080963973643681816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056162730178) (lf 9298122896727891165262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 9002812825677532119052) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 117660831105052) (lf 909828286778523704) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 105558217064476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 105014500835364) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 990873288056373268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1098989367538286666) (lf 1269911)) (node (lf 5704884293) (lf 8265105207707556298792) (lf 5704884293) (lf 5704884293)) (node (lf 876645) (lf 846774592856358962) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1098969576328445988) (lf 3318163) (lf 3318163))) (node (node (lf 12349415590) (lf 864770298393133072) (lf 12349415590) (lf 12349415590)) (node (lf 100344827939109294114947140) (lf 8043645209526441345082) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 990902981514461258) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 882796790993518630) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 909818391173873702) (lf 1597575)) (node (lf 15839232170) (lf 7896161305839299887120) (lf 15839232170) (lf 15839232170)) (node (lf 5436465229) (lf 1080969471202000960) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 1004423677276291154) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 878307490117713936) (lf 7674674294856513683506) (lf 1140973575)) (node (lf 7852236821) (lf 123151745384472) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 8707745985290935238668) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 909830485801779260) (lf 12282159251)) (node (lf 35738222026781) (lf 1008922871206674460) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398229021) (lf 129755190755364) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007735) (lf 7305757411287486660628) (lf 1007735) (lf 1007735))) (node (node (lf 15100813457) (lf 756683904919994384) (lf 15100813457) (lf 15100813457)) (node (lf 7047094343) (lf 7896071250339426730030) (lf 7047094343) (lf 7047094343)) (node (lf 1597603) (lf 936853738470637628) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 936846584397053988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3473761) (lf 9002857878166480322602) (lf 1613957)) (node (lf 855780147877691534) (lf 5100503064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096337) (lf 8855446067257749012544) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 7231790286609372577804) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 5100560408) (lf 8117477217419641045042) (lf 44533509398541)) (node (lf 101717107859607) (lf 1080987063388209176) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151175) (lf 1098983321835044876) (lf 5839151175) (lf 5839151175)) (node (lf 8389615723) (lf 1098955282677825548) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 9002947964452679057476) (lf 12550627467)) (node (lf 516155) (lf 7600842277067709333544) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 882798991828877354) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 7748542319452104507412) (lf 2023647) (lf 2023647))) (node (node (lf 30239321546759) (lf 927820693310242832) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233317385788735498) (lf 8855392014166615818286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134156258156740) (lf 990899676537126980) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195179) (lf 909834881834975268) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 936849882931986480) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 1080956277062172696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 63228026216531) (lf 1135024762163740748) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 765688909446594572) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 138549404860440) (lf 8707709980683172020280) (lf 3422724115)) (node (lf 3825541145) (lf 1135002771930857500) (lf 3825541145) (lf 3825541145)) (node (lf 6510256153) (lf 891794096455729172) (lf 6510256153) (lf 6510256153)) (node (lf 68727732019293) (lf 7453232284685629177876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270359) (lf 1008913531800387648) (lf 8707854103567829532742) (lf 270359)) (node (lf 9445602264933595545760) (lf 927833887450169384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827031) (lf 111057050353712) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 9003074038853966594068) (lf 17249050817) (lf 17249050817))) (node (node (lf 31338833174565) (lf 8264925050528321617936) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 1080963973643862070) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 990900776048754758) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 114356189265956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 108858631045168) (lf 11476787339)) (node (lf 3825623061) (lf 954865381221548056) (lf 3825623061) (lf 3825623061)) (node (lf 8929206034056095482002) (lf 8855401042256591503444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 7674674273965792755724) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946361877) (lf 138549404860444) (lf 936849884542795832) (lf 1946361877)) (node (lf 103916399648923) (lf 1008911876090232860) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 105015708942372) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 6936777493816350752788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 8707854109065387671632) (lf 1237135)) (node (lf 125357547602052) (lf 8855446054063609479208) (lf 125357547602052) (lf 125357547602052)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 93465468026916) (lf 3293453) (lf 3293453))) (node (node (lf 10994520702000933650442) (lf 8043645186436697161744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465414) (lf 1008908577555447866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 111063493050442) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 6936777503711955402790) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p29532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1e1b883c6878b0dc41e251a38362468a20ac5610829104e2b084128833158420c42c586920b12164c34905910b2e1a482ca88ef0dcc23b4319868e0c62189c34706250c461a3831083af06b40eb41d3835a074a0ecc1ad03b109c60d8827084eb06c413a447f86e611fa23cc37308f107460d681d087270dbc1c944cf8abe133a266c55f0999132e2af84ca85870d2416142c786920b1a13cc1b104f109ce0d8827284ef06c413b4213835e084a1cac36f07290e461b78390871b0dbc1c6438f86de0e3a1e4c37107910f2e1b883ca88fb0dcc23e44c78abe131a264c55f09910d761a2835c86bf0d141af435b868a0d6a2b7c55b0add14362ae850c8a13157428445078aba141a285c55d0a1515b62ad856c8ad7156c2b545718ab615c292fc36f24f5495e1b992568b3f167c92f51cd8abe47328f9c1b123e547661a491d8870301141c052858c4e196a3c7c8750f1d090e0e881d70b96090a941c0eb021d019611f80b3015601923d0c7a102d51eee43a87ba8fb321d43ec528180ae061a93fc6270ca949f60a0810aa4f7017c2e88394a4f302cc057802aa4ef150c2b75275890e127424c8f3088f70dcc23d5273869602ac0885271831a0c7c937c13502a949b60c7884502aa1e763fb879ca4d71b3418952698c4618842d051459e7212248a252678e5a1cd4386447b8cee11ea932c37306da12e2931c75b0c221c3a847d07b1df61244847447b81ea11ea930c3710bee168292fc591003e075a18ac34706291f163f487c4a4bb03ac23e525b8b9e496602981d6a4af15742af84768b9f173c2e58748a4ab0dcc075847aa4a71b3418a51f78eb647da928c37308f5493e0508236862f0d1c18b524d868e1b3418b4245869609120ffc1ab00e207fa925c241249318bc31585a0a48f06ac038820286c71dac1b14eab9d56491c74d83d91d75491e755924707ae3a7a923c3dd1d573abc75583ef1d2d491639a872b0d6d490e3a686eaa4830f7c1ed9148a47f00cc91d523d835601d4101523b8b5e0de23ffc8390ffd48e62c6858f0db145ae2e8916aa46f041c0aa5235888a06640508787907e21943c380c8a4671dac0d08360a46318741a18253014208d2430c87d10fe2182917c0ab01b548b63af8360a4571d441a952298aa61d4c2228564a44f06741b052258f7a1eaa911d2090eb21d22910c36f0ac2157c1ca45738ed615ca90fc075040115ce2ad81a10ae548762d086830c29486e07a847e856b0d0415a521989a2136454c5217857245aa90ac07d078d1f1e44487c6a42720f4908c87f0f29482636486c70b41469e2f7863283ab06b40ea516b835a469a898d08b07b2420275ac3450eca0b941b14ea99d5244f490491309d533aa41ed83d91d693aa68b583f31d51483e1a28362a41b0594063520b826e13c2904c3e107b23a62903c61d049a193220bc561016e105a902c07d0795480e901913d07e23ad2901c3ef07ea3a6289cceb122fe0fcc89c51fd8aa6066c8fe856524031fcc420c843108147fe3b286c70d060cdc38751fd83360d5a8fdc6c502720be28fcc3470daa47de3108748a3eb15741a386d70e910dfe022837e8e231a2c38851f38cee03d413a51f18cce1a6c2d042d985c20b645e851ef8102164c2c8858d042604ec01551ed81aa01a232cc6270cb147ae06a8098a3d303a435cc04102111ad635c872d0d69479e42c87aea3cb1b841fa8604a3c707ac73751e18b12160c1c851df8bbe180a8eec7b710ad21664398858a3b707dc03651d1807647428ecc6a9024e0b1a402c80510ee1fe28ebc63508a5475600c801100cd474e012801106fd06d601981ab0b6e06d28e8c0d500cd473e2d98037093e0de28e6c6a9024e132a8e5c80510ee1dea8e4c04306fd471e3128658a38b05c40b782450e7a0b22088c6270489042e365850880df0444009810a80db01bc007806ca387156c2b951bf86e246fa32ed1bd0211195e32b872f0cb947062ef83dd0c0946fe2fb8085079146f607380e5030d46ee1b685bb06fd105e3188416a3730d2c12150f98ac218c420d4007836243e2001c007000646e28dbc561082d214643b8804800b001400085c503850e061b683808f7b21dc3de481d8bc246da3b9c77310391dbe3b78850a373177c1dd4807900e21cc40d51b790ae18128dac605100a21dc42b47b990f21ee21c0c5bd09660e0211fc34b047d202e1b6837e8eef1ddc40551b38f7221e43df47b790ee1eda3e0c8730f8146c641f91af90ca1e1a8d6c121024a00aa8d5c123023e00aa1b0c34506c146a6050824f0191469e02f81d6a34b1f74444887a86ab0cf41aa51a381d209d28d0c06100c600aa87cc0e90cda09d287ad0f921d20f6c87a50f987be0fc487250a5a14a43e41f990e4a14b0f841ed90eca13b0fcc8864e9387524442737c1a7036909ee13d90a52139393e7378e4f05163a4a852d1a11f7609f4855427ba14a0a4c13d828f1f49468614082971f2d467e7c2828b2099427684e90a5a14a0a1c14e8f94a14b3ec414190a4a257094412d89d2a13b3e9c84e828b21c141b6836863f0c7641aa836d06d0c8644aa82ad19f20aa190c869519f8c7e18ec829519ba336467621a843f0852312a8cdd19918ce11045085199886610dc20f8a1aa32f015c02d8186a32b010c1c151938082043a7a8c48509263d428c8c19b06a5) (ReplayFast.packedGroup 6 0x4d4691586eaa4771d3c91d534fa4f209129a6c0b704894d2e34b82b4a693019c9a3c01b02114d1633f81071eb14d0e3d18816a68304f40c3533f85c6483c99bc72d0e5e4cda99ec88502ad4cee3cd87e4a57304d436192b902ad1e562968794a67306dc0fc8240a66b0714120823f0e7a4cd299bc1c5048a4cd60bf82c8a5e70cc49795333840a493e05b924ea59f06dc0f840fd81fa4b3a998c2190cb14c2e1a3930aa65f00fc1be532d8b9a0e4a94cc19b25314cae074810ca26344c48395329904e20f2993c355264b055c991c79b0fe54c8605180c6a43b186c051921ca5fb180497e531f8ece470a979d2f5040a0d840b6817125e54c763b49226a63707e4978c135064e4bc2916c19d24594c662eb878aa62f39a473183d71cc94c56102821ca6270f6c83c53118d421d22987c3af261b187c200530b8da20c54984c6710e914c1e3b48360a60b187c11a53038ede1eb2980c05500cd420e84183f107be41c2841d07507b6420a918c61d107620fc3e3885f2462192c0fc85fb04454bfe365853f0e254bf6050861d24394bee10292bf02f2493297cc32d0ea20d5297bc52d0e9e159297ac2050e561cbc18b8179257d48d61299234a5e74afc39b8316a5e31b0c17d52ef8b7a0e0a976c75125d14bae3b4865aa5d30d54973c6ed25cb21343f652e3838a0b240bf81108c9f026c0b2864ea5c3010c1be52bb8eaa4aea96fc16525894b763da8800a5b71f1c3c152d98a7e15ba96bc6c5075e13c22fcc2090bf14b568d582c8a5a7029420152d18dae1432967c13102a94b3630785a0a597025c04a802aa5931434285846d0a9d4b1e222825b25314a5e30d92968083010404c52c586aa4a7c06352c38c3a094495d52c181564afe10291b8a57b086c84552bba54a21a432547e98c021d3429a81370d820ebc37687e909e11e8690887a0a5731bb4442c79d110949060ab9241018d4ade09c84f0a56b084c11052b380a6075291dd23b0ac948369068156a56316ec1bd52af883a15ca956c5d107254aae09b85210d8213c23f4c7e911054aa60a186d70a151c6608081548c9f0bec0fc91b88c93193c38c8648a54f063c2b252a5831a4a8e3aa8354a5431c84325529f8f121fca94ec0ab23714a6e3ab8354a4b702ac92d52998eae0d54900d2010ac94a5e0518400a52b217c326529387ca398a909c15724261592948c61b070e100a434c7f510d14a3e0cf856ea51b0b8412a834ea517067c8e152898f221fca943d21f00d149de2b2884110cd496e31391b8a49f18c48dc524b8c3e08da847d275211d1e2e064878b0c9949068d78798a47f1dcc3fe523b8dda48ae426883c8f0f1e1c9144363868a0d8a90fc04f00a2061a3d3c7750f4d1ca60b58728a43b031c325878b8f1621a2905c6250831480e3608864a3fb028c06451f78c4e09023f3c7e7108947b607a867704ed4796007801b021d478e42686f0a38b1bac2d686eca35316e490e4243835a090a8c8c34b249545160d6925aa27349d48a2488b8b5a4792444c33d23f9221e901913890ff156c93b487d87c2490243cc3f3247d21de36491f690eb0d0c9274873867a48aa437c365247521ae2f2921e90cb1554905486382e64712421c03b23d91c463ac8710907316ac8f14357867a0d5a11ac3430469080e0d58202840306ac10043bf86d20efa415c197235115962a98564856f0d0415b41c38352070a11bc343046d0eee1b483ba85670d0415942b186820ac217bc33f05ed08e61a1823884670d0c11947f7867a46421a9c33d06a50d4619e8350869f0cf41a7437986ca0de2233c36b08cd118e1b5846288d70dac235446586d61192278c55509e110062ac84008f471fdc3d147f58fee1fd23f3c7f70fcd1e2e3fb878a82d7210c0b5479b90861e6a407c843101d205642188148fd3210c415478990861e223c8c8430f2100363f4800c8f6b1fa43da47818fd21e023bac8390ee920de41c88368eff20e43bf481f9072207a42fc86510c5204e43288128f9321943e447d390ea1f4a401c8751005213643f887c904f21fc41347df90fe1f7a3e8c87f0fa1212644488488ef322243bc482591122092408c88910211f7644487dc8fab22243ea484b90be21ba41ac85f1069208642f8820906721cc41947cf90e61f3a3bec8730ef91f3643c87cc908f21dc423476d90ee1db240cc87710311ca644587289093221c394466590d619922c0c8490b01211e42385808f5321342c047a7909616020b5c7a702d51e963d2816a8f471ea40b5479f8f4605aa3bcc79f02d500363bc800c8eeb1dd400647718ee200323b6c76d00191e560c785530aca20f443f8795026a055443e86c30dd620ec44487dd051a0be217ac33f05e90be619f82f885f70cfc17d44ef8aaa13ba1ffc55907fd100e2ac840287730da41dc43bd86d20ef21dbc369076d11a61b584689ea3126c7a8527d8aba49f2935c34724d5042e2ae810a86c706841b15259835a49628cac36d232949860d79260a4a70d1c929525d86e6497290bc5d1242d48a60cc9228a47b179491e527b833a48ba90ac3712429486e33b921aa40b0dc490251cf86ca473a8f0c05523c147ee19f91fa86ff0db41bf51c986da4722088c34b022109061a58240848f0d2c123441b8ac2106a282c55d0a090df61b6837c87070db41c1437b86da0dea1e6c3710799)) (q (ReplayFast.packedGroup 6 0x51662af8561287d515e210842d1541515654b84391551514e39894518e7e1aba96ed2e50dd132a62af855d19512af601c92dd06f12ae61f88378948f291ca288ab90a5a2af2a28c5170a422b02982c0a52609513e2ad855d0a8d51362dd93cca8970d5c94ad2950fe1512697286eaa88f08ac0e1544585720baa90dc55f0aba486a92bc66b24ad486e075847899530dcc90d4c9f9952497c64f54438aba1584a20c5eb078950fe02a838ea64f1d3c37852df8a6a10f4046818b0e9a0cb412d92df264d4c5e36b8143062d4ba63a886c125d1420e84193169c7338e477883db1ddd50f60d681f6a55b017c9564a4d8a1e14542848afc948f291c5268a48a8771d8435b5439809a070aa0dc07307be506aa1bc7df05f150d62f28071077a20343e287810f6a0804048824b1cdd50ce22d850f0a0a13a41ef8c50a86313a4628542f8bd60f22a16c5f707954c0e9818e6ea3af177c1f093f32856475c301542b80e60f84048542985fa09daa13d1cd04e94fce03985df27e550961468fa2903f207c3e154238572075aa0fc44907214fce1f083baa7b30ae413a51738d5245ca92ec5850b0610141c891b580320f2266cc0730bbe0f848da83ba994316dc01c8e6e992f077473741c189e649720dfc65f01ba06fc0e083a70746347c70947a78eae15920e0cca10512325a0dfc65f01ba35e41448cd8835306a40df81c10f4d473e3bc87ea9a4706349934d1f81aa38c2234c0e308d134461a383450e120ce2234c66308d134063828ce78b721a3a661c0dd197f0a0c6bc4c9b8c7a370a438c5b927b1197e68183a71a3512462fd821e81bb32fc6738c9b04f20d1c1a4834504e24d5413980dd0cbe16543368d010672348c6888d0319861b6c248821b1a3e473c4388680a39f124440f87ff08d2473c27383d9240a3422680cd2319860a7c68053e78f6e070a673ccbf19ce16cc6814ce7997e0d1c1a48d391a4532fe67393e7197e508467393e70542325a9f3c3470692373c1384e3180764f9a6e7c01300420262673cdcf2842507c6738c97054232fe9f98cbe99cf339c9f982a11c61339e06a83a319cd50861a3834926a9507e1d38dcf84ca0d1c1a493551b9e0a8466c541d880a114a445c5e11115506e27483bca3cf479c30151c1812614848e0541984a6180aa0bc25304b62992a0ac66b24a1504e1a3834b281d504603880731a7a4ffc6d7540f844e08742f68212a7d74fac2d585a91a054fae6e185b71a3533269ea93eb199150362c68614a8171dbc2ec540984b6094c5ce540589e611da6e7c3470692373c69c8d78a7d750146e193eb1bc70e646f1540780e20242a02d3eb074e0e846d4540387b2477aa00c58d03b14ffe1a3834b27fb17dc9fdc08504254f569ea93cca7f3096c1298b98a7ef27dc4eb825114214fd62c683c8a7e70d1c1a48d38a7e31564052816aa3af0fec05d91d6a7df12b435753ed903e1eca9f5c34906964fa62e8805f03b14f9e03393e5803202629f1c405237d4f8602a8392a7bf01d42f283bca7bb01cc04951958b7a12b48ca4279868e0d2407a867704f133de2f586149993332467b53cf8b4a4f0e31e86029a7319b41394d2d80420432693c5e1248d33269e78d2705120a0c1458cc91a5a4f0c69c53db8efa1eba9e1c347068a4f0c03753d98cd61c1434753d78f5a1dbc3d788590b5618f4301857b0bb14f5639987410b7a1aba9e9c7330e821ada9e8c66301c6119a9e7c347069209cc9aa866d19920a8469c53cd807e202a9e5c5bd06f54f26335925ca78f0d241a282eaa78b1ccc3a086aea7871a2c19c53c186920d2c9dfc05303a14c7e223931ea417112c90553bd865621ca962c755032e096c96252dda5ba39ba9ddc1af035a0902984c7610ca919d633a9308a7731b0c37653b79e2644041508faaa76b02340c58156a76716f48e445718ece067c2268570a76346e41228209039216829d7c19f089a4c7a9d6c5ed0c294c36052930ca7571cb439e8654a6a31454360874f031e4bdc1979350a753050c36b8508a74f1d8c35940a9814e02a401553a5a53e0d5a9d1c1350d860be2926c33524994e863b1939f88a6470a9cec697023a0ada9cdc19d27230ba49c853998a5a055a9cbc7d90fc14e5629a92b8a72714b495c522ba4561bc29c8c765241d4ae619392b8a71f46b42665373831e4dca8b9c127099d293628a8a4ca2671b0491d40f39d5621f489983f322e503be07980ef030d4e36294852b0a262cba9c5c03f00d54e2623684c6a70f4e1c294852d147d4e1e551852b14994e1620d844ea70714a4295852316454e0608a811717b14dfe0c9832b0ea24df616e8352a6f71d44360851d25d14de631880b708314d2e08e934aa6ef4d5413d42fb85f61f7c3f6529b83364a6a95bc6c5256d4dd609b851b246d4dce09a86c50a2e0bec99d8156a5fb062c3a6808d25f948360c587890f3648328d8d1b1018d48763a9819924394dc608e869702d61f6c15a433f88da132a05ec135067e062c9b78151017a4db69b6879ea6df1e5c9b6c78f02594d769ae813d04e14d36318934ca6d708fc0bf82caa6bb47cc9ae8272a6d31dac2b7536781fe06240aa5365831e10e497b53638d821bb29b0d33b02a94d7e1989232a6bb19d4284535b807a019a9acc11f05854d5e13391faa463094c918535581d209c29a9c1270999) (ReplayFast.packedGroup 6 0x13cc1e54dbda37a043a6cdc6a926a5364610293169b1f1d4c300922b26c9360602e838e9aff17241c84d7d8e8a1cf42af8125099a35ce02c81869adf46646b78a0f0856312a6b7c441084e281a6aecd5d088210fc2198a109abb35745188435141d3576221843718cd355e2e281c29aa7354c14482a12195354e7a7828b1e0d35366a6828b05123cf26a6cf03054242f26a1cd4321aa0a847844d4385160a247ae4d4182fa05ec69dc67504ed234e2b080ad030d234646888d30b4134de0c681970326267269ac833103534ce699810701fe2a2a699ca3d02062be2698c267054934ae05187f31a531e240644d259e923f7415091809a0f0cdc9164cf58c521682677c253014211148d8922891131d5c4444ce183424da266ec08309f60f2a663c72f0e6e1c3264fc7590d5d2df62ae934096db067c22680da92d304dc3a347fb831e05523a3c18f02ad170e335847e8a8b014c03340078742001a253c5bd095a0e0a1e6c20524990ed62118b6c86d7489491e4007a8b20dac6cd8d07000e37641da858d0b0615742b083cd0176035464f8d5d01c600bc66887b30efe15141e293cd042e37546d68d4307b6501a1e6d459000e37642ad856108a10daea2c8d07000e37642ad85610ff651a464f4007a8b2001c6cd8d3306d6341c1e6829b094d0f36141828f19c251c46634007a8b235743218731083a1d0c32d8d3306d60ed42c6855d1a0e07ac3a380e3094e327c2e18969079a33746f08dd509d22df40e581f5000e331c13e8ce08e8f51646998d0700a60ed42c78747030a0a2414a8ce1198e0ae40fa827305fa090a3fdc29b01c50daea2c8d0706d60a8469983b50b1e129c145829719c2331c15c91a2876b0ed43fd8ce099d700ec03d91ea876b519c1da8cc704fa341a1dad4671a0e0a241da4ce596fe109c5b743b59a660ed425347fb8ff6519c6724ce18abe15846704ce59a6607d4029942299c335fc92f8d2899bb157c2b08d3724be3772663c55f0ac2363c92f8d2a993f157c2b08c9e957306ac115886a8ff71cc439f86b68917122c1eb94308b8712ac90d45478b764722253c4a71b8d0f362ae856100fa0f322a2c7430e62156c2b08655089d13b6370868081c7038ca2180e328be1186044822081c7371c2ad855d01c6170c66381a70b5600c42a284ed19a2151c25783a71b6611846e644ed81c6170c66385450062371c2d581a71ac235bc2308cdd1aae25a42768d7288c30f842ef87fb1572120425784b108c133760ba873106360d8401885ab1cde076c0f681e10506354c69294451a99335e074810899a300c441c4ccd889e36e22a2c7310e7e15143574cc79b8e51641d08d06965f113c6f8446186d21eac3d987ff28ca36f46e984610cc2211a55cc55b0aba1ebc42c86050db61522526c5ab1cdd25a62ad855d096251723fdc4a524351db6256944e8b87038c398855b0e7e15746cc8cdd27de151a276c7310e7e13ae33c86ae894f0e84a2c8ce088cf4d0c20044618abe15842e285c31a62497c6d6445f89da13ac39443b5807a07d41c4c05300d50dae2af85611a76497c6f640e3a8a6038c1b58381094e119c6e083db0066371c2d492571c3e01cc1b4855f0aba15842598c4f18a231144b4837908be11841da87f90eda211c02383891a6912ce92b84851c3d119e25384b30926119a0dac55b0aba146c0da446787be119a259c3df24ae1ce42ad855d1b7a13a4a198c610a4e2c2a253d2571bea37ec6d9848b07e2119e2ad855d18a2314c28b8b0686d7495c2ae8cef19ca33ac274836b09062c721b5cce519de495c67584e907be1ce4a19855b0aba06d62938c6081c7371c24080e319de33940da8cf506d6129c66e85a900662ae440087b519a220e4663436b99de0f7c2ae8ceb09d2331c2d5836b19ae053c585436b8062085c666943519a106d603983df0902371c2d285df036a33ac2538cdd00660de43fc88010ff621443c088591b2106d62ef83df1b8e506c42888570bbe16949e18cd081c7371c24084b3095629345978071035606d470f8dfb1b820dac2f285a900660f6c1bc87f910021ef440c8d4123823624071866308ce003442384bf008e34d62e092211bc106d66e38481096612ac5268b2f00e206ac398873f1afa37d46d985a900660fc41bc87f9100220643da8d810afe51cc68686b7036a0b340f08d34a8e712ac6fa836b0902157c2b080e308ce003425f8047071e37526c0c8190f7a0dac03881ab1a8247046c080e30cc6119c0068847097e011c2e092211ba935f62f294731b7a13a4a0d880d10121f143b984691afa35048e054738bca0f7c2d4803306f21fe440088510f6a506c68a88391acd470633680e904ed35061769246965f0e9c6a04a4d895612cc2ad855f0aba29346cc8dbd1b663704274887d165d36661d38dc69b230ef403991c0965f316463084d9153929366e38217096612ac39c87310ab605d40be855d074e36f46d98dc11b3213a40a78b2d0d162cbc1b0832b149934d669a8d911b0251c615c8006a85319b4a14546f802200840844de78e0a152a6e3d46f1bce371aa37d45328db16f49e6546ba39e0d4aa34c0d508a1519e02a92209bcf51641cc8de68a8b1c142ad855d09621512a32c3db06f1518e2ca847ea8c330cc64382511781517e2ae8561010a17dc1e6545d8e121522a2dc66d04ed))) (q (q (ReplayFast.packedGroup 6 0x2e165c2825b2a6d016e3a2874300b64a040ec5547826e4db2a47c757291d55166e786b8aa8709444dc554181ea11f2a9fc53f0e192e165c28bd4aa7b2c04a9dc25315a1310e6218253174d54e601d806693a327944e889ec970b094c5c249c786560ca44e35537849e2e2a4e8c25113a130e65d8824f183d28ce4f1825114652f0e5cc8601174d28c6518953b13b528065e18a00946328c4129824f18712f0ea9b825b2a7128c65cf825b178528065008a30aa7727f41288a2aaa6f30fc1278bc8a82f54dca0b89a704a22682a9cc253174554de54989b5049e29b2500c9df04a22802a9ac01500460262164d20f02de0b229f2c00f27c954ce6e78276a95b1cdc39e94acaa63029411c552f84ce52eaa96c39b1a9954ae1eb83f11d5954a6382928eaa4f16e430a55258e8a1d0c0769482a20b082c0434e83a20a3a0c1f990ea96bb04fc5ae55238636089aa90c19f015a112406d551f8eaa0d4aa8ec2c703ea0b2aa8dc08129f554660d880f12341545e57f8bf9064e3102a8ac5171835544e08a82b0aa2309445de550fa24e18f4892550d87b63cda899c6012265540ea81850caa17180491d5425a84a3b5aa84c66d04e9541e056841495e72bcc5fd8323160154161458f0aaa07142c239854e80b7016ca6e54f595e653d2a80c19b031e065451e54ff8e8a1d0c32e54fd98860cbc58054fb8be2084aa7cd28f089d53de2e4838ca9eb310c580832717f54e3ea59938ea9e7254c20f894e95eb0c74194832b15e92bc618e8c13065e2bc2a78ca9103122bfa99fc66d267d53be0d7822082b70ca4a63932302b5513e11183150425309ea278c27085a10e460a54ed8fba0bd2a75c18d0652531c9918150a64b06341949325298d2bce194831d15e553a659a825129cf0ca41958ade966b0ca41958b34a9bb1d1439b87430e5e5372a72c5ef0791538e03c8077030d538607882ff04e1537e02c8390a9bb173c0ec54db820e292299fd33f097153664af894f0842254aa6bc179063153060b794c0a34b46949dc4b9b885a2e6aa6ac5211835534e0288128a9a303fc0818ae4a6d706bc0d681b126d5533e1949374a99b1c1c34754cb85ce1acaa64c01d0721531e0c6832906a553162c785950c65530e16382c502460752a60c17f01b552a629994a8a46f04d41919236a97f06b40d882c4a97b47b48e654bba3460c9c09a936099eb18b467a530fa2424c3c88954b983424e42a5bc1c505ce51eaa5ac4cb098e04941c854b386e60dbc263533f83620dcc33b85a085c70b8c99f81c510c552c601d806aa95f06bc0d69352a91f066c194948ea92b1334a4a84c6a95b14340bb84cea9571b0409b94a98dd622164428154a94f1b0c17b54a58a5e19fc37854a38fb20ad2877d0ff21de0e6c873549fa93e3f7c0ee9020a9431f343d6549f83d607947b643f98a5e0ddc1fc54078e5e1cf4a0352018eae064c294920126fd1f563ea949e8173008400d80b8a93f1f74158822b05ed527609382caa45714b443c832f2455526e07f8103164149b69368564a93307140fb4ed19aa6190c6a1cd431da252647f54d539aa63f8c769828d1f3d526614682a11f41525e0b68508a92b048423e549382ee0b2aa47c52b291d52463ab948fa4021fda768cd431da935366a68ed0a91b14fc285548b89b231faa44c03906f1521e8de8128984f10a4613548588924a2aa41c0f1030d478e8f187eca14b42947428e7b07b239f236ec6dd109152061338efea8ff0f64437547d828604ec23e547b824e0b229f3d3e70f5551e600d8066a873171ca1c544581e25112a3bc18d065a21caa03c68d0d5d209e41387eca7b700c4a0393db1cdd51d686982891eb551ce09b933d26c551c607f812c82bb067c397856e82b305640ae815aa51b00d473747958e9e1e525c1cb83159a4a345ba5467872202cc11f4fd1a8a6017c3188d7e96bb04ec8d041ef83de078c7b94b4d94be2d7416b8b4c9da33f44768828d1f353f6601f80669cb73f2472d83db1fb1519652f8b7509be2dfa9a0d3411f920f9c72d545d82860c62a29c05f03a9513e6148427187d4f0e05793c2a88b0bfc13b54359662320c9468c92a86718f489e54318e5e1cf435b54238022006403553f180a601441654f639eee3b0c1468f62a36721ac03741c3a366070a9ebd3f10c7e4f5a9f8cfe90c863f829f7c3e108014f5e31e8fdea7930e647e753c380f608fa9d8c19d241d4e8e077847ea7331cbc39e86aea6e307141645369880e46fa9a9c0ab047d4d1641f885f0c893a2e74583d91d114d0e9a18fbf07c239429a1c3f307b2394a9a0c3e507da3942987c3db1d214bf602a83909a57110c69552f9a4924ec297bc55726e113b62d684eca5af07ac9eb51338a2a44ca90ec43124394b1e0c79398a58710f497e52918eaa4b0a946c53326891e561928794a28b4f048a24d4181e23502677c19919dd25a628b8968a4bf00c4737525780665192914c34327e14896052930ea44304e496b521b88524a42905c199258d47ae0c8928c90e3128c43851b18ed2483a0dac5310369468e19393a2a333063497c4879831e4bda435c75d10fd0d961b28878835706ac43547f78eae1fda7a4c4ab279137d6056920a9bdb05b40bc80da9bbb37746f6894b063e23fa6f6c321065a23a26eec93d12ca376619388ea9bab01c42f082009ba7) (ReplayFast.packedGroup 6 0x112c05581112c0f017cb0356098d3a1ac28cbd19703b15816b0282a105163c022cfc36305d2167ab01c19101fe02340ac87970f321e3c8d7812d02ce030a2cfc7690c4e0d8c919927f042e090430786092c064eec2cf56078ba20e422cfc2e50b3e57e43574d4d9a860e846a656059d9e0a347cc53618cea09ca339c13526c24bc2337c6730cde1d22b01c3450ed2156c31395fd24660d8c93f87070b721a3c3558ce10e9214f42f492f30db1580605791b884bf33440f587af0f9e097a99dc267267557fe0c4818b135157f633486670e914cc63668318a49702949254b6da4b61d9c226933116d957ee30f81b910e957e634d86990b4157de31395f58c224c22a9bc60b2a6d4e960cb93a4abe7150c2b555f18d3a1aba9d2d3a5019157be13482b4abdb096cac055eb888e18943b3865aabd31d949d855e78d16327aaf2c7370ebe184432a43c38786106aaf1c7590e19578601183caabbf1a0c64f554d898601741c954098d3a13325b6c0ab16d93fee30e80a126313fcea04954c9ec33fcc7fd81ed03ce3d824e5c5cd0e9127264e5825b04a227224e5cb3b04a6272aaeed2ad048a18c4a7b55db8ec615baaecd3bb005649e40298244a01b07740f4900cabaf06b41234069802a007403445c38976170c25a405980b20e3aaeac19706a9574e0cb87551a560d52a64c5932991537e2c794deaba301a402780550831573e21892c49fe7418c7f98f82ab9b01141be55cb86561d44a24937eab9317cc1e255c784ae186c214864cab8b1cdc3958654a97b52f48ec55c38112088aae0c1b91fe956fe39587350d5d56f68369068ab771cd437a8c9e800f001c6e355b98ec6470aadbc7610cb555062ef93ce959b2b145668251158d545e2dd861495e32bc4a8b4c93847a07525cdc24d173532466488c930a422cc261fcc3f2a8119262eb8648a10b41dc73583db2109562e87383a721fd43be877958b21d60e5c87852c384a64b0a2d7c5b70b5d55560c89554a91b1b2ca4654b78d3e52da969c61f25a556d62d8925ea8f71aa4a3d54538ba2514a22fc55508bd119e2ac8466a633110c98c4ffb9ff6077c7c74fd18b963f42ad9c40b1afd3fce0f08ff29d5f095c1288b3c9d533aa475783e507da0f4c74b4e7f87e20f8c73f55b181aa195aad6c013003601aa7fec1e11ff913de27b81449de33bc424c849b1df5569e06a822683e307c43dd87eea26f17bc1e24eaf9d5e0f541f391369d5f3a7c1e78eaea25b569c89683a12275569e1d3839922ad568ea4f95a2a33b56b48ce95a7084e3132ad7c015003a01aa93ac0551afd44e61cc83a70746455a7aad13924ea126c2428f54a4ef49dc64155ada33a569c6334b7f886a2dfaad5c249176156a61cb83a52231569e8ce8433083e31ea944d289069d103e2e4840f25f9075602981d4ab2f05dc28450198a3e14ac6404f85a0323f140f0914699cb3e1483543b599ca565c21c83b4ab4b092412b8bbeab473e3484481e11ff13e167c281e11fe956861248bb683a7172c0e95277a4ee2ac4a45c4d1156d49de26f948a987f30fc12482571791192e3a992770c955506aa08b5aab3f297caceca5304a2293a434c8692b01566e26a8b76a68b1d4c9a28564ab3329545a982d71691565e5b3842d16bd5656951886990d255fa7dacfb307b63ed293ed27d285d564e62a8c53085a3112ac8c1af043d2dd65a08b5704a22dd283dc5b31fd5242e5b184d914a922d645a890b09b2243a2d7c5af0b523fa27e9c5ab0b6216dc8a641d58b96075277acfe107b23f4a778d07b093a3bba245cef11dee3bbc2458ef4ab1b09345324c3f987e09345d1554196fe09445a153db863e56326bec38d1afe56149ed84f71af9469e20791a6a7b735fcac2801b08f941fe33b95408b6b16d49ed506fa0de41fc1cc9076a0df0e841d3906eaafb0f4c1f29070aaeb55d4abe9077072e41faabad07320fa0e6c84454f1aaea53c2abdd57b086a10fc60e52958eaa4a549524b19963210d42148b0496332c3c20f8b18ab1f145c628558d826a348aac5d0ef074a0e7c87154f1aa0253c2ac4c7450e86561e0778478ab0b1cf42e494b529ed560e0c988d6ab031d541ab557f8eaa192aabec39f074a41baabdcc1f086630faabcc869254555de1038095044155d6a808193031a2922ab9c6c3026a2212ab8c205066a087aab7c0890439549639b813b2a4a0c62442c8850dd955b606a928aaad70dcc00b836d005255a608484b48fcf21e43f392f0aacf0cfc2a55503827a540aab2c7050add478e19591e3298d4cee19191fb26764dd2aa9c5290ac954f62f78407078953a662194e9065e54f2909c7450e8617c4109951b00fe061a621d55304b6310a755c5410e1921f60cc921281e73aac079887d07ea0fc489b5213811a14ac90955638cd614328f1c53523c5558600a801d00cd1f5608a86c304ce04b43ea878caabf06bc10e4a05865e281238cc5330e314c6e3ee931aa86f50dc3eb555d8c024ee28d2d1a525e12e160b7856e93a32e144e8555b86460c945815559807602620adc0ff02b55356a6a8c2080f701ec10f555785363d3aaa8c25317795026a049551186155560c981891375554e621824f179955461278bbeaa9f062407f952eaa9b27ec511825113b1552e2f38614aa932e9c1928b8c946728cc50255378c261682940c84d0dcd)) (q (ReplayFast.packedGroup 6 0xbe43f087dd0fb221ec54c8daf1562496c53481fb037207f415982b10e2e1a4c34a815f023604648e287a9297604140064daf8e9a557211cc2391b53067475a4239847236666838ab28473067411c831b0eca0d8211cc239156236643f1874d0eca489c1988a7f2772180454c4d999486220c43d88410fba4bc453f833124662abc9b28a988fc7290c29a8a9884731da49d882cd263a29cc521833114fe4bc413387e10fc61f643e4939b14b208e4534859f1b322abc20e8794847306e415882b302ce1c9411c4d998c4e4baa6cac5830b1e1a3a6c4ca430a562a626bcc0a10c3a21d496d80c89ad70b9434f86b69a7b34f47608ea107ca3ada6acc94f129a00aa462c8c5118200aa6a0c3eb07d23a7a69ecd3d07ce0fcc8c34d3da2a20fb489f4d199a320f9c1f991829a3345341f6913a9a0717ac1e54cc3950e0b4c5e84cbfa222443c1cf910a996b521c0c34ca38e6a133a64dcc9b16a62e641268c1e99373abcad58b6896bf0f945af4c95ac0a42dc1448f38971716a483d4b6387ce0fcc7f049c98b32162c30a47bf8b2e162430a47b98b060e4a38ec1af2bad19066cd945328f511861a587670c4e1d2219dc76105ce1ada0ffc349023e520c06ec69f058d01369348654800b07fc06e8d791ab201345b180051b920d1c3a2873306920d2c6e186550c7a2e541338b8a83ff01340028460809b340c6ac804d194607fc1a5834727fa36bc0028dc907c2177c64d80be83ff356466481dd1a0502fe2d891e72b690136044821501ba365465f8d02800b340c00283470696013469e85ed0426008465f8347069209c2026cd03063607e410e8089198500166ac8d95042e2d8c69e8cc9036e325419d8dc303ca001410d8ca31a0607dca08803119a20b3468c87ab0f661ebc026804b00921ef43bf87cf1b5206ac0ff8daf0e3a184405f825d04c2023c320818d026a51aa05fc0bb017e50746da471d868e0d1419c45e3a3aa50ba002cd95196a35646648dc303ca365410b8b631a7a178c6d781ab0f7e1ef43dc87ab1a06001441c45e3a82202246ac8cc91b8607942e2834703060cec0b9834b068a0eb49ff8d3d16c62ce459d8d0327d600c441c871d0f561ecc3d6804d009601243de877f0ede36a410085e3139202ec06d808f083a10140c6813508ce2cfa4e4c9c90bb1346669e8cc916c607740e14cb58436328a5b1ccc9045634f25afc375110e0f9c1f18eba90ff46f4259c03d02190c361868d4081c754dc38740e1960e315c2968c5281bf346406f94591bc1037e6e380df0ab615841cf844f1c21037e06f8d991b82010c43f40df96c615742b080e11b82037c6fd83c50b0a4f3206fc0df0b56371a06fccb500e600c40d38e6f0f6651646f0836701c6037c3ba804d000d038665a80310b6e39bc3d987ff0966495c0708dfa8967120424c84b31c5903861b294431c55037e07080df16bd2d8e6e381eb1ad52d7e6c48ca91c3d21fe3a18731237619523d1c4392c291d2e228859f08a51c7603881c28aeb04f407b41c38e3a15dc2ba81c304011c7673785030f5615ec3de82008a074f9c73744ef8a0613f425a445ba8a602dcb03433382de0ccc5a9874b0eae2d9c3a88b6b10fe13ba199c45b06662daa22dc74d16d2116c277d65916c1116e3a5871d0e361c540b7811306662dac3a78b670b3e4ebc59e8ac92b7215bc98f89cd01421074287853d16be062c5b281370f4620b440b84ef25a6116c1c284bf16c50cce3a5816f241e05bc3a58113059a0b945a483610e2e1c5418d8333169e2b2409a8267286e0ad2b2fc33324a559760b7920e96c72d8cb2dc69d098d59662708a54acaf1a3434285a0acab0d2c3178748aca749a432d5643895a4f2ab12c75d0a7e15aa0a0c1412c8534d601d96249a3b34d468e93ccaca31654347533da67a1baab27c19d06b559360cf856cac974b941aa56498aae2c22b23c54f275159160a186d70629056e16e815aac5b0dc42dc962c8ccf57f433586670302132a68ecd1d0b7a34d2b21c13d005558be24a962e9a3b34749e68d34a5cf4b9c1a95641a6460d4aaf0d5e10b4158fe34e84caabe71d74af9563d82de5022b1dc76325154b460a192d08d9f1b3c36985a0ac7302b420c563781060f2a696c0111a5958d624a8dbeac6705dc26556318ec615aab17c49d19d958b62f585a0ac3f4fb4b1340758ab2155403a85e5077d3476b0f8d350b7634741d48e2e9adb33446b64d1d8b060ea468e839d1bca4f842aa8553083a4cbcb168e21094211b471383e90dc23184632875d0ad558b6b168e27095e0a84678562d87d21232b15c7612be158a63b195f099b319fc66c43b98ab215541dc41c1894a0702b11c5550aa6588ab13c5550aae19842314d3587460ea46e2453781a6234a246c5550aae198424685371a6a118a29bc5550aa61b842468536ac4b01f401554e3a9c6034ca9c523f8aaa155c2478661247e21bab11c6e10a6d48fe91f8462ac4301dc03e91b6876f15642aa85df076d0ee603983b8ac3f0ea47194539829a14e2232c5550aae0384232561d87722144417561b81d600aa1bfc5bb06fd586625795cc8ebf1d7c1ae4c978b6e325ab0bc52d065a482ab0ac7530ac952460cd9490ac274ff48db56118d061a2467a560f86921a7c3a452cd8c124b32b06c6272b6d3fee12a87551ff550b6042942cac17) (ReplayFast.packedGroup 6 0x4f3432a858f2b560d141a6931d1d6a1d2403594232b5a1be4016803d285e09d419892392c56139c2fd84bd0cf21a3c240846d067e12d428782630afe2dac5b38ac9066648aa2bfcf6f253e392c03980910ef6214440c83bd0afe118a131c26320364a7c1ed8e4b9c9607749314e4b9cba07ac725426384c61f2c3e688190f5a450caeb95e507b60e9c72e55e5874e407a8a1d5e522863e642348fc2a28739bc668857908c6450aaf2ce9d10723942aebcc972b9f573c1ed83a71cb1573e1d38fd6ab570154aae95b308960354ad54df787e20f6c6fb55ab80aa0e442c78761287e0e54a2994592b5a50ec9e3874905d642fc13b830b06020872aaed45900aa56acaae83450eca0674a5883611bda53044698395287e0e446bf86af0b06163c3a486f70d1e0cfc1989238ab571d8432d95a58c4a49d264ad60519295576b1d9453187e326c21995a309c6567aa87c9111202094448354fd85ba0b4c5a3549daa4e1abaa43c5e70bd21d22a41cb53049e2cf2985c6cd06de4c2c3a485cd2a6d50362c1940ca823504412c8257134d51ce2dc866b0d1d51aea6b91b8a8af49242d085ed2371297ea4d81071495095612a8a5ea8ab1d6435b454989e61522a1bc5e70bda4a72a19d2bf044e082419c93b1193d2f569a694e517a93d6e24d8f5a938b27141278adc97ab46fc1204af397aa0b4c579541d89be322a12ac9b504aa2a4aa08c99f14a6096c52f53ff88e24fae090963ea7cf0ce41134fd38d6e1d643474fc98cd611f22d7cfd30b5e3f242d28fc6a7631a0c34485a09d7b315475e8aa0a5eb4bd43219432a5eb44ec31f914ca0db11143ca4d6b8eca35aa59ac19f01b52bce1678a9281c70c6c579906d25ea038c59a506d86362bcca7e92f501c71b340715029a0523c7424c8f28a053126c24e91149fd74d348df4bfd865e2ff27f4d06d2a1d2f5653b82dd17a93f9e79c84951e6530e661c8a10872b173434e83949fcb08ac2f08d570012080275ec4df18cd346668c8ebd1a323f947594f7787ca3dda7f2cd1907ca3a72259c481090a126c7f28ed501d612ca7bacfe703ca07ac7ba4fe79fd207748144f7787a644d27b8c69f05953dbe7b781e503ba3f947f388711fd53dbe7b781eb204a409c438902a9edf3ddc7b788711ee14e5ead28b9d049a30c29b2c7612ca54ca6a81854aa6370a6c1418ee3200e4c4601e8cd6a5d701cc04852db9daa4ad61428fa0a037406c7b481e51f8d406e0f581dd20354a7e94f81eb03ba407a94fcfd703ca3daa7cec5951f39498e0f28e58a1ff095412489d6a1ef43fc1e790f69ecb40347b281e51f5949763ad865aa01b07ac806407b80f6089a545c11b151548de308821ea4631c14a9352218ec61a7435b51ff815609128f3c0ad0c4a112c8db51c5831e145c2b251bb887214ac3255133993e58443449222a19f1d8ca424861acae57c2323c6e710c2191a85fc6a929393f2e82b82891df5325664a8fcaa15f13cc83f50338daa0c627cec20923213abe192826726ae4e5c9a54d999d5e0fcc82790bf20023e746cc8cd11f3136667ce83f307da3abc85883e1215e1eac3de8d9920664f8c85650bf9f3a0f841f98eaf215e0fb485890ab215b0e8485650b98be613e41e550ab880a581a83dd42d249e0f1a7cec3f31d5e42ca7cdc4f92b913abe1fa8eaf1f364cbc78484af219d3e6e1d08eaf07da0f841fa8f9b1f3a3aec86296191e0d3e76781961921713e6e85f96191e093aee92e84051016003c00893f507213abe9e683ed07c216f475790c32196435492e8eba9d5f0fb41f082a11f3a3e7c92e8eae9f27435475dc3a121793abe7d083a11f353a86145829d05423bfa74fce9f05120a6c8554e9f9e520a0c7864e2d838a0912060c0a30ab21fbc3f9878f0f1205ac0968147018138ae29388889c3f4a7c0624e118a6a4ae46e485fb0f264c6c10f4dfb863e4a926f0c2d704a221a26e4c135064e055a6e1c52128e537062c296509b6b004401d92b49b3308ac6ea4ae995ea556c5744d8989e63d22677c0072bf92ace2af93109557022496348cd8a6248da465c5870c290bee12d84312b2905861d786c50272488417d882902c2204c20042f783f20bda464c4bb1ba612e2065c03d2c350316062816101951f8e21c91328e8f1d1c55f8a9f08462a9a3a3d45728a913c63a881370a42348a275c0a32b9d0bee2b2932909e10ac618f92a5026a0bea08dc2b1156213ac5578a43023626b40c588cb119e2a64046843b0fc61d1c559874f10f220fc1978693235e059406147478eca579430891ff24c61a2402644eb834213ac9c88a5889d7046c0ed806c85631d9452182b1155e06843a38a7f24660d8c75a831b066e0b345398ab304ce1d3436191a30fc21f743ec887b26962aac34e856f0a1e13ac375487d8e3e0be23a3c2b126be2aba158ca43023626b40c584450ea61f8c6c487472c2a02249188a6925e629fc521811b135a111419187e30ea60ac23f1ca43066e0cc4559879514fd1d1e08d89ad088a290c0c58d892c2a33bc41e8a6924224bcc53f813506461d1a34ac76906b91a4e21d887c8563290c09a9233155e046c4d6844510fa2a6211cc1f905e907f619b875e83f7581c6cd415f851a3e4a08dcd99273629643b2823903f2067452188cd11921f8c197922706623ad49078a7f14e60b3409a86c304ce)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc3f4842312b64b4449f8daf1106220440a885f25a60e8432244279cb63b7c5c1895316da257c2138e5b1da23b7c476837306e23b8c968895b026e259c3608b6d12be1d3c197818f1bfa2554290926d26a203e433c926496db396c5b68e5b1da23b7c1b983711dc64b444ad88ed12ce0cbc5c189530052007c012801712c61fa46ac4ee39cb63b4476f88ed12ce0cbc19c8ee31da2396c76f896706da0dbc5b6894f0f7e258c300911b0732444a771ce5b1da23b7c49f896711da2e0c4af94d90f293b7e00b819d003e4e440354ed19cb6341c4ab88bd9cb61d740cf856f0a86255427088bc9d7b3a8474f47a1822a0d043d093669d6b05c49c8469585d21a5274bc337044d3a3e17481fc9cbb0db41b783711d463a5c1cd8eac9cb7007c00b80669c9f02346e44e03804a005c04c4dfd820e19fca544d7f92b60cbc4b4495792be135c59c89569a130c9c9dc4b838c620dbc1b880b708352d0e34f943a96731a74a594a95816e43e243fc2e50d3e0b1c0b78eb48fff160c2c7804c8a934d0c72d44b3a2023f8c1479128805b00b443f806d0ec2582c942445b89c62a52016c87f00aa00b431c80ab00d9038e36595e708f900b60368b43242e581c02a836f28b221fc0d6845b255a3f448b5924f096652c4a90806b007e00f4a1181270ba2038c1a584cb005a46dc93d85f7286644cc59c88c90a923b445c1402d90fe038c5a192ad22d6049c25984cb242e581c02a836f28b206b422d8fd1249e52c4035803f007a00b42e8834b215636a489987fe9717350c1d38c948fff50cc1048b39042e18542d187ff050f0a1c14e8e9e850f2e2c76c82871d912e2e142829f1f491ffe81487ff1cde2d167dd8f97051a3b323ffc7b30ffe2d141bc83a71d1e0f6c88f4b459e3a445414690a6968721fc9568fd122d612cc09391d91686132a31cd34d1afe0912071c87f069651641b78639035a581c2e8916b096644cc0714b43a58247b2071c0e30c7245acb038055296221fc036924f1b522cfe10293e681c718e4956916b024e12ccb03806d00aa52c4a908b431676516443f863922d612cc0368055296256b4035803d007e2cfc5a18b452c0e493c1b781ad08b61744956812709962ce425d85ed2a4236a435a9217042e354c6a190ab03d6185475e858701c63ed47274b45ac0e493c1b781ad08b61744956916b024e132c59c84bb2a423f441a5841d1bda46dc93d8b450e561ad490b9435042e0c54a7a902909c62ac25a2c74909fe15fa5a1c36f10fe18e40d6845b0ba24ab48b581270966132c59c8c9e967f0dbc43f8639035a116c2e892ad22d6049c25984cb16720154035803d0d6a485c2eb8d429677559c2a74b398cd62b162dc945695730c9c8d2463990fe0d2ca2c8055269a35fc122817902e202ac943803f2036114c31c487f809201b2437c405285d18e61d195a28bab43fc5cc824b13ed15fe337847c8a47520c4e644b38b9a1aa49f0445d827e44121ffc18f0a2e49b21dec3212771098e289852b0a462c720e1c4e314cd024604782208093098caae809100920d143b283ff03850cce296818f2475070e06a8765068a051ca2c8d070442521ca4e4049809202440a382632aba035402a95b328b20ccc035938b007a1174110821d077a1d24a4386f90385117602a806b007a4e2c13183ff077b326c0df83db00090cce13184b280930124af480910092051c131959f09c630fc025c7630d6d012602a8333077a557406a80491d5a0ef4aae80d500aa4e2c1d38e9680930244024804b04c6557406a805528464e2c22e83ff0eca12ce3b1959f093f138c61f445d868e0014684940f19a2085c70183f325ad0ffea1181af028e098caae80d501b20154ad994590e9217d40478213044e0d84187930b0387567c2718c3f0892478430a41478b9a1a749f0408f8bea0c14109404b84c6557406a80d900aa514c1c2806b2b5a4e2c01e808f0eca3ad41b081470096293c59b8331158a2ce413880ff04ce3c120a3cedf1ed60cc413882892005023e166959f043a0c6c0a3808f009708ac0254147883a2d1459d86390326547c3f9881509c6051a0a4c3a70009051e1ff8b4308922cfa047c3a72029012e1d390408093024413180bb28a6015480f8fd71bfa3804166806b271600f489a8f41192e16dc3d987af0efe1ffc3e78049208a012c1f99175042e0a6c88f404b89360de2024c0710456070c0478b4504ba012c02481490296051c8e7951e8123514c02a81ef066602441de929e83df40340f78f64877b557402a8405072216341ddd42307910cce016806a8123514caae80d51c9601cc13180bb06d2406c1ed8333012215ec2e0877b25fa21441fd83ba86d301549c5433381aa392c03980d101b20154ad980bb28b20f6c048878110020ccc1d3836903ba16dc664931b06f2404c24083bd2056127c43f8ee2877b332435695fd0d561d2424284930bea0c1437b9025204e13d436c436980aa035472583a707b656cca2c8d1b096621bc92b8f750b462e2c2f686ad0d561d243798614866701cc05d83db01221e04400877b0f7a15fc1d388510f7a0f6c03983690666069c0ee85b71fe217949238847077a0bb4136845d200e47b4812457fa4ae17542db83339efe2ae47b94263aaba035406c80552b66107405d945328b218d42258761089a0e54a1f839123c2) (ReplayFast.packedGroup 6 0x24fc1a987f30f3649c41d8892703522464194818d12521d5449f83530fe61e6c938813529d60224013858b0046166400a891d011a0fc41ef88972a420f2440581091e59245648a81a9123224ac472832d12a61fcc3f5879b0fba22dc49288d1122e0ce48d1894504d303e41468268916f06a448c81370a42259c45b494583522464196818d026a0544044955e927f06a448c82dd116d2456494893f125619e40d489190b3a06c42c581ad0d1e0cac4a289270ec623944a987eb0fda1f74426895f124a234429e89170ade468c133816f1ee224524afc52111d9251633c894511c9254e0d4891926fe22da4a2c1a9123224ac195852d1b1e247249fc92911ca254c19a8707122e04d40d48919127e1d5445b8945011253ba4adc43912af14ac94c495391ca06c40d7926b122e04d4494893f035224643aa821d011222dc4a2c1a91232063407f815124221fb49be493f835224640d881af063649ac18e8916920306bc91b488d835e129ca9a821c90fb0b940d881ad058a0b0c396965c894f06bc683931d0767272410f41a9835223921d8c52b12390db643e82b48353009c00a88b7021206a448b81b1035a0db417282e9122a240413380ff1d923b6c0ee8ee886db06c40d6889f122a0b4c13380ff1df90d7e0c4936f06d906a647281a904d703fc45b426983623a7c7dd41a9836206bc198926b062205b40bc817d06261cac1af8269125624fc0d681770e6a0b2c48a88e5065e23444928521035109a61a280150cb906a644681b1004606b400a8f251e523bfc7668edd2172129c1358269123a3c841748f1d07620ecc48080390b6e06a249fc8e5065e06c40138015116e042407f8ea11d9923460a188d08de3067c4354079802e02b41a481270d525474469951900f2036a377c6f10e2a1bba491c2e900d923de31894e491c3194432995fc8b5316dc2d48f8e91bb1a6c2e943518ea251241a848d986562c4246ac6252b6d23460d881af0dae0c62467d5352abd231e28685070d96153a45cce6520e20fcc84348b38eaa512a12ad41104a9229e21e84231355224600b86850d1a4be2416cd2b2bd91f8664a952d1a851efe3b0927e8f3b43d47404513a28e3a741ef913482c3144c21081608f3305fc20d46458c4a19522cdc0ab1c59120e2eb843f240d0dce12c931886db0c9c93742fba50220f200bcb39002d00a6a5187e0804b3d4479984892281007e30d82fa802f007c014836d002e0dccab4802512bd02662418f30804b007cab588ce803f2ce404c84d7003e2ce446c8098803f00949d78e03003d009659c80250131165e2278459015a106a2c4c7512749007e2cb8589003e23622cbc4d70b1116461d4912e88270e1c9694371844e0884198821286df1d54128864c803f16241b78371004a104c9d788cf0a7a007c26d88b311aa231c4488387075e023475140258ec6233c2a1853d0f7e007c26d88dd1166238446a860112b60ebc4638b83290a22e49618890803f00a400f8025002e136c4624589967202664af80990c8a264418d850f0b1226243b1853d11ee25bc4c38923026e25dc1d787e92406263441693af0f3a4ed44534589813219144c8831b0b3616242cb859111a21e64932867911ee06543a7850f06e20dcc07f94ab130e4b444a2896f026a1b0c3ca957307da4cf2322c36d06e61c244ab409991ee143c4a98099127e19144c8493f8b3616242cb8591065a234407f937f264624fa4b3c32d26ce4c8c9bf495392a648cc4c44963a5a2152a4afc9810b3616242cb859109c22342325c61d0c95233e26d84d3119d256e1b7837106e645bc25f915292472e0ca4284131246229c961898c92af1e6425c48d989b623624aac61d04a210e432549538b3616242cb859109c62342322c02906da005c1b9868b0c89253e34f86b2927f0dc41b992711236251496889869237063409b815491db1b043a886ea917b05f43a4489f8d3e0b12414c5b71579204e3b292268f3300a400b81088c8b042425c435d8eca0d721b5c36b1cdd0cee34f833a884f1cd438740c383de3d8204cc957013222f44b3409991da1b6c04c87bf0c8a030c9d7889e81870dcc1b886450db602643df841312a61e64968893f084e246c052894f0a6a062c04684250185191636d80990f7e17ec4a7853506de0dc41b9895f10521d3c0c78df5113e023421d92b90aca24fc41e92d1242235fa04cc36f0c8a026441488131bea258a414c95f031e1d3c4a78535084e246c1b8837312a653642b2883b107a2044908884d244a4c344ad92d1127e37241f08d08813319144af818f0e9e253c29a86db004a0db400b837106e6227c04c843b01e615942a5883d25a24844727893e902719144af818f0e9e253c29a86db084e246c1b6836f06e20dcc30e860108721e8c9a2883d109a342449f92d10a96457c1cd91488c8b253c213891b06de0dc41b98645064e24fc968879912a6104c4b192c312aa227a3ccc95b129e14d4213891b07f60ebc9018829102653cc9124645929e00941b6801706e219144b187991d524ebc04c4799884e246c2098953014a253c29a8025002e0dc41b9841d089a227c04c818b011a39741d7895b25a224fc061ce4f0f3246bc061441386de0dc4312844708251916213891b06de0dc4961889f0c8a254c4aac4492a0d1916213891b0c0218743a6853506e2)) (q (ReplayFast.packedGroup 6 0x59628e894c826706c40d6813282b322340d881ad026224bc099c2e7113d04c6133810f80ca06c40d681af206241341158ffe820b34746d04069911a259419788ea809322342268069020a259449e8dd92abe223448383ad00ca08a400e81ad021e09341258961113a479c4a881310092210c80783fd202104c603281af045607747bc410f911a241c0d68ce4820b11344468065035a04141248ddd19c904162268913120a557c04487511212238c0c68e10818313644c74069889a223403480c111d622346ee810f004616640d788cf033e087c83383c9263e2722060c44d018222346ee40c180d22234475806911fe01a40878751020a1fb442680c111f614a4478410f80ca0924471410586aa4a6cac140c18ea201a422681af0182124437640c18d8623a2034c44d111a01940d28ddd00d2043c0608165026a04cc098893d120a223c4a382f3049214b43f787f30fd61fb43e9879b0f8e21340ac87210d7e1af411b8235037206f40dd8203125a1f0c3e081a90eea160416681b30cfa041415341598ea201940d881af0ae21bac2fd8679044a02240ac80f904d10306446844d1bba01a40878027002a03043f287f311060bcc49e895d0d86468c3a7852d0dd60a34145826a85e701940d78751031a4664124955f043e241448780890bf64e4a060c79b111a11346ee8069021e06bc060895d2ade4b1a060c79b036206bc17991990fda213406089470a5a4b1c3fd808901f208942fd93270cf209a675082691f2d03063cd80c105e70194124955f1556243a060c0c10a5a14d44b8426b82123b32087c3b3275e233a060d1990fda21343a88135035e0ef41798d2280d322342268ddd1296030409a888d12ca244c0328249035e01a4087899880d303044898065111a25941248069275e04d444689650b1616640d7899b0eaa348c04486150449043e3ab956f1a45030609a850f0e5224ec06089990a5625d2060c88d12ca03044bf810f088e1124135410f836206b42b6816f05961cb42b540c1836206b485f898f031a244c03282490686043c20e856d02de067c16188af11be0b348f581170181043e03280a50c3e0d0c0d881ad261a119c40b81130fea043c1614729911a25944898065049206b4ae0444d889a244c22f893b11fe01940dc888d12ca09240d683291fe91136446844d0e520cac4754729865e113644680650e52224c0dc844c8e5306c40d783130d76117c4688065125e24d448188e7049206342908728912706b422f888d089a0b44175900a889b2344483890d11c61d440c6844c8e5313c417992ec8ae309240c692ec88bf06c40d681af06260c4439a9492876706bc1d9435d85d20d72217c1351bf90bce2fd95c2855f2054969426b8b1616640d786152a6a0892087c2cd069d019608781ad035e4d4c03241a9836206b444f411d9dae09fc7d1406580ca043c13581a911ca1152032c10f05e60194a578897115610bc47288ac80cb0bcc032810f023a06c40d681af295e4eec11f88950e7a1cdc04d817902e205fc9b583192722227444d88991142066c1a08893059e099c09a949125ee149c28b88a511460cfc454411d823a0bcc032810f036206b40d793bb047e1cbc39b817902e20c641578905120e0d8419b88e30f2a244a157c10f05e60474157840389c622ea157c1af035a3ad411f411d85e6154c087826b035a06bc2b8811d08061ca49dd823f0e7a185c04d936b055e24ca201c10f05e615c408e825b05df06c40d7905105de40ba08ec8ab11ca047418f88fc823b028c0cc81ad035e4eec11f873d0c2e1cdc0bc817f26d624e408e82d711b504763ab833d0fee52443f9850f102a100c2008385075a1334285898b132a1a5c08e845e8ae3043c1798571036206b40d793bb23ee08fc39b94d7129122ae13581ad035e47dc4be457184d6096c2b892990e52250c46889790a2e23d2394c25b2ba515c613581af063615c44a1955f043e02242fd921c85e706a4087826b12f6019448788e5132e186c2ac81b1035a06bca5793bb047e22ac44b873d0e6e026c0bc817126d60c6449b8947055e4e444ae42af868206c40d681af04b61d540cb9051205e3fe417882ad85e60ab4157872891cb06b40d791f680cb043c0ed81ad035e005403248978352043c13588e5112e22aa472c1a9021e09ac222843112f522de7cf8fab04fe3b4a450c89d11360c7c4494897885a2282416c52d25311c760cb882c8b3b16742c5868f0d5d15c60d881af06220c4c0bc87370e39007e0cb801e891f0c84aea426b816e18c438e41a9821e52bc9dd81ad269a06bc8fb823f02e21cbc9cf410f835224640d788e5031a043c135892b0ea20cb410e844d0112249448e88d11c22245a135c26b021e2402226c1af043e08742fd80891b85043e48e88b7002e24a41358897124e11342b8876711ca16740d880270b1616642c980150c22150c384853f238e24840878383124a578423e891f020e32541d78f45091e3cfa44bc26b122a23940d489190eae251449588970c22245ca778135011224fc99249458db622da494d535125222de49588e503520ce445b88d1124924a6135861129dd2456472826b0a1e14ac29a8927125615c4308953529dd09ae13588e487631b2c388426b84d6245444b83b1122d225e0d881af066a49aa1d8c1a912320ca40c689290eaa) (ReplayFast.packedGroup 6 0x144458885151615144628b852d18c910b62168b0f0a2e318a0dac1bb0aba06d41f1c3e30a4e563a1f1cb0b0a222c1a1e8c1bb0ab615742b08c491896145c58241bb837614642ad856107c60f441eb8ccd123206ec1f185190ab6158422783df07a2247248cc1bb0a32156c2b0844f123106ee2ae8561288606ec1e243e38a32156c2b0891f1b660f8c597491f8a32156c2b0844f123237c42a383eb195514663a187310caa1d0c398865b123e15842ae8519078a2484a268db29243247c2b0855d0a320f142ad83f128d232aa48fc3d707be0f443a187310caa156c2b0944d194e51a46dc491d8a8e32ba28cc5190b1a16642ca889e8a331cc428c491992320fa41ee8df09233381c1e88e188a3316142cc8595009906ee2c2855d0ac248541e391d3037637341fa8ca683770fbc1f88cbc836b156c2ae81b5163e2c3428c8b2c836b156c2ae81b50376314a48bc69b0d321cf444f9308922b19fc29986ea9163225c458491389ba138454f4911a84a0a84a82490d8ea214d4046815a8d431a8409084c892130fd483c4907887614a494c490585423bf246fc6c10a420d42034c13700d10076828908d05163e3200ac0150a52007446f481da7be214440e49039df63ba41458ec692030e6475348ff8b72533247cc05d1ae523d63a992a68b9f02349064007836e001c2e740b5816a00aa217c6c3085d23ae384866b28fa494a3c3c44503321e1a350c4c71b361a8413a4307860e0ce2474c30f0289187e30f953091cf1cf439786b091cb14f42b7816f067d043602280eb09520432471c5f50b4123462e489ca802f005c9b248cf802e515a462c017158922f600b93b09177005ca9b47ff802e1ffa458c017269d22be00b8f9c90c3005c43040cb802e032a456c0172cad22ae00b8d348d9f005c367404d802e01320a0c017028122a600b95d8914b005cafc48a3802e4b52450c0172c21227e00b92cc913b005c5ae489b802e33d2054c0170151226600b92f8912f005c9244895802e4b2a449c01724d1223e00b9190911b005c911487d802e46a2421c01723e1205e00b92088ff7005c8d547e5802e46b23e0c017234100ae00b802a8b43005c2d046ef865a51dc97286ee86db1fbc3f587d90fba0db23bad1bf20f644dcb00415f98822bfc3398bf88183057c7c0402383b656ba00ec0c113310056013801d0046005446284d912d91ca634e943a8e3b1cdc32d471982f622f2112c58704491bb612d871c891f1d44247436f8c3a0dba099c1332a1d1afe19a92fa850f0c6c14344f1865a13c235eccc919dd19f620e8b5e8ccf157c33345818d963aaa2b8c039192d15ae0cb8ffa82330464af744a7849657ea248c1972bd911862ad846088bf1a64aef444d9a3a33a21fecd1d1ac50ef668e8db68767347470a43b19a3a383a188cd1d1b090bce68e8d4685e3347468742ef9a3a32b2156cd1d1c2d09ae68e8dee84d3347470642379a3a386a11ac0170452019493c42318b9235f2117c75123c508b60c7926c844b163c99f42038a4252aa0dec1890e31056e0c9815a837714c480c41a9863a556a02dc5cb00b506960c694ce82cb42d46cc8e7082af02b48db410f8d3a579a024c8cf2abe043c024875d2ad904ce0328249049a2582098c75d25fd043e446810f036206bc024926b026223ac191893c8263043c0d881af009249ac098831d11d104c6194810f835e0124099810f0262239c4469237125e019449c825112b624c2098c10f036206bc024926b026223a40ab888d1279055e0d881af009249ac03281a9129209444ad8940821f04cc0ab81b1035e01249358065068606b44a388fb126e04d408788cf043e129c0d485fb12ba265c948818d0eaa18741288d1d1fea08c41564133835e019443e813312ba23ec0d4899704a21d54ab78971036206bc024926b128e4f6c28785310a3e260c1d88992826721f4099815702ca0bc40874165836206bc024926b02c904ce0ab8065035a04cc11682311fe905960b288e8826704cc43e81a50aa621f40d881ad00ca0d0c0d495910bf606ec124819b25361fcc0b581131ee106ee03288eb12c225340c7861d049a46ea0d2c0650452241c0d4950f034906a6480804882af01240ab922d119d0696471891112b624220abc1a5009201940d7815712ba23ec18f821f205a1844128899682af06944678049035e557c10f80890c2206a44758961129a04d40c7852b0f4620f4908832302ad06a6044806503520c7c47e88f104a210e406a82ee83530124032858b035e0054816825111fa25cc9b9852b132a40f43828541207e26141c18499207506960d881af009249ac4748947036206bc024926b02cb24f40c781b1035e01249358065043e17ec3088941129214ac4aa41598fe60d3a034c52126cd01260248069287a009c00a815911fe0ca408488df01fe06920acc2cd0656059408781af043e01940d881ad02b2467c1458f7904563d9a0acd4770fda21343a885fb23c6056437441a580ca06b40d78eed1dca08ac76e41658656043c3a882cd035e087c2fd82e711ce0594133887311d21fb4468884d11f24d8c28e88f082cb064c4584159836206bc35d86c306262502034c049111a06c40d7896500d2056449e88d10622117c4ac812f125e15540b2888d11d6019401381ad002a22ec084818901fe1e84776822f1db9))) (q (q (ReplayFast.packedGroup 6 0x2294af34d8f914a327a6a7c8a519521bcc2a84cff9a9e077467f408381060f1a180c3010e713616a26942f210936060c683569aff449c74683f3221d35f61f283ed1d11001e66480069ae716349024d67915a4f2a6b1c177010e1fea6acc5291ab10c4e18b813b12920c4a6b0c1271b020afc46e4b8186921fec015818701e20b2a5bcc6f9030d2d6e0a0963694a70f3c75640f7a98203da4b7ca5316b5146e5bc8a6109b22e021f1c65d12dd098e1318c6118a6146c586426384c60f8a6acc535159516468969139073a16426a3c3a3074e384a01bc0371c6d1a9635285d2997b048465e4d459cfe43f41f38e809a77189c0ea4d35868e061a691c049117a1c3a68ac55b01de12e2687c3d31d5934368ac913d0736460a684cd091d15242e4858b669a130f8484e4cf5a1be39e41f990d899df07ec85f4ce981fe38e2672c69d025133369d5943a997f22f49cc4cb5875241da4bac0d3196915de4ba8577052e3d3a4e1c191138532f623884c894a7294c26c8b58996b03342ad87c0957b040c0838a368da30c643688abc995f272c7ac4cad80fa106a5aec7310cde12e22aec3470aa215745ae44cd8e8206042664cab9c4a0f5c6ff4ca9914a1aba653c89d0fca061a64bc6d728b9325634d81d8992316e4470868e8df3006437c471d8e561c7252fd49b14be2ac2208c05d0822061a620c3ff19211c46003871097f3035c067818697071a8c2a84977803225da146cfb11f2a0a347654b7185d650c24c7cfaf131e3c625b6c7590e19075e00381d68d4347cc3504b5f8bd22d7636885a092ef003c4bb4ab395661a942d04b45a16a0a2479b490192023a541d08e9c92030e9c4804b3996723ef41d08fc696730e9c9e44b2f89a22cb66158c2f158b136454544d189a2137c26a8c36957b1b542d04aab81de4942546d50d1e85296e71f8e4707b239024e5c49b093a125c8a546a791a20e42351c6a70d4616824d1c1410a15266e11480650c5e18ac4569398932b1d6411480650d561d2445e49938be615424c8d3b30d69263e14490a28e031aac35685508df3008409444c58df21c042a8405d80ba13124c6c7c10152021a4c5c7330e8a19524c4c98922220e84885498987320e9c88c4987997e56a4892839b222d26163f28d80930722943584981a37e3aa24bfc8e7261125ee0db8cc9030e1fec38849798eb21c3a4bbc01b115125d62bb8ed292df04a40c3496da1c20a84787496781d225224a5c94b2251157e452855e92cb1bec398495f833a036a4acc2991f7513a6a1d86b50b722292060c4e9018125564aa8103020e26724aac9ad01fe27024a9c083030d201e0a08508830705cc0c180da8af3177ca0c4145828a061a2bbc29505323f8a181c2210606089a274c2a11f95118e27485770af2506c403846292a34ea49fe494d80624baa4a5c2a11e45252633a8274928f07c41ab4945928a0a5413e8f06928b3c4c144909e81ef036c6f680f701511ace359869904e91316262932c928749d4aba4941a89a195a49fd1312afa421c1e79078927b112c8e3493b823e03da49cc2e7266924d675e8b44926758e4ae8493185fa47b2497c53d067e1cb42b7492d8eba4b622dbc5b7291124ae2589192925300f421649278102061a492c18d05ba51c2490c0a30c360dca48fc0d3019a10b248ec4ab28e5238e1a2887f0e1a19d447149198e7a173447cc1570721037e06f88f891a3037c46848e181be2382446c0df26c121de06f94868aff037c2bf476d81be32d23a4c0df2ca91d0e06f94e283ff037c0ff473f81be561a39cc0df1a7519be06f866e8e63037cafe471181be465a386c0df2c1d1b1606f8dbc8ceb037c33a40ef81be03ba32ec0df243d171e06f88768ac3037c8a2455f81be22322aec0df23f1156e06f91bc8aa3037c3a4418781be061a28cc18d063e5904938451581be19bc9d144d19522134454645118a2214545b984d916e1145626f959a8a23296452d84d114b910b606f865c87ff4e3428843d1865a524206fc73101be514209cc5c7108d037e06f813882d704dc1ff41399b8e0e9c0b540df82721db406f41bba82e040c7f941b5801e4d1a0c2c9a3059e269a0bec2270442083419c4175807a04220b5c3a10abe1584a1f8dac8273143c0dd813902d6145439c855f0e2214620b5c31b027206ec28787430e720614398855d07a206d428a83370d162464386819b0bf6184410b842d237205ac28b8b0f15a6186c128959482d7318c5859291175904e60dd855b02d6307409c855d18c2143c3a18739030a1cc42b081b50a2a05d4345870d0c22085c63391b9175e0944a20817d09d2359a0becd6102ea156c0dd816b183a04e42ae8c610c221c1c10d821718ce382c655891d1a8a095c12d85b482eb156c0dd816b183a05d45ff831d02721574630850f0e721cc42b08da30e2613a4a208d9c82eb156c0dd816b183a04e42ae8c6102fa14545868335249a0ca4a2f8da309d2367209cc55b037604e460e816b8e6205d41b083370a2904e62ad81bb1952247c5ff813918d21cfcaf381b482730c7419e855b0aba318409c86c50ac2312c2af8c5b0e86154454f811703264dfc3f987eb02d648a43ee864f175d247e39c817d062a0cd428a491d9a1a13a468a4919aa2a2bda28cd2191536137c62745158376156c2ae851118d231842908b0c8a23) (ReplayFast.packedGroup 6 0xc2c6b08da086174fc4a588307061e0c2a199c01511aa005c09195af0d3e4fc4a5881d50ec20d24199889e87ff005446a8017024656bc34f93f12962075406887610c1e0d2493981cd119e0cce47086ae84c72d0c00a41d5802a1a7c3b0801711aa196ca608d3b0595048e00a869f002e1d8446a893d0cae571493f86550c461884a6181d5024e048c15f817f02de05dc166841d01aa01ac9c595af2846513c01e94e506361abc456854f0a1603ccac482630a220ffc1998f8483ab1a7c0ea82ca87ff0ffc6e648d798a6138c54c47fb8a1a142c250854e8607089c1818338861f0c3c10e4017921e250400b8761002a0d2406780950362025c3fd80d7030e235c078869f28b61aba4a0c017002a06c46d48227061a2dc419c493784420c34109490f802e195a46bc2ff0612087a351c6a31cda4a4c73346a38d4641cc1f9908a8d470fb41f39078861b088417e822684df46fc1104017802a0d24304876104de02540d880970ff6183c35180170ca22fe4186855084df06c4304826f09d104460e681108617508ca07426f91ae005415c92730c1e1d840d888d5002a508c10e940f061609bc449870c91af1d8446a8015069256b400b865106021c3200bc7610c1e06c400b865b0cda4e6233bc67728fa47b2451d4bf1145235619d801487d7099c09a836c830335140c083eb1cf522d6105831882bf18444bf4015802a057ca1e8667922e50ea2cec33504250b56078818683c72a1c16a8a7083bf33240ef81e319f50ffe1ff9490898733fc664445b8866523a201c60909d10bee83183a520b506066a290e882bf00546668609002a50ec274869d035a030c45a413b8a6214d4642412982762252043c2e90671008e0c9832b0ea24b9a00ac0150c2256c422d8015802a0604ad84015810e008c113931d0ec22354030944d059a00549d78049122e1abc2fd81f524e608742f688730b3a194406880d9237e07e420182fb0cce2bc4109889f19ce09cc01088dd02ea04a457894f10cf20b340c3870109861aec25a850f11ae1ffc5488aff01fe057a46bcbed1582304c59980ff2901100e33c85fb289a183c201943f0b22194446e889f0d9e558a46ac44b11a921ce44e8a78825300141d38da6810f04a404347ff8ea24b74439440394ea292420184db191a08bc62d44039582291c377408780464ebc00a808711ae24dc4cc811511ae0ba44ae937f0fde1e3c49288fa810f008c03093af002a1d8448b86af0806021c11093090ffe4da431088ad1ace153c4874087810e008a201c7610e3a23540c189410805008e542802294eb2a4426d8c369493292426d8b268dd3136c62d4023804656c46e3802286673d4462940238ec2008c93f86550dd2489c1988332921f03cc277c91318a50ccea11833286bf136c63e40239b7a1d84307821724b618249d78015059a4efc011844b0ca2034406c93cd2b5e56b4a1188a519520f241758175068a0cc4446855111c21b6444f88ff11ba13bca1f802d030e11b408985070a1e56b40ba9423121e2b9c540826714ea2fb407f835e95032a046748bfe95cf413c1d39052921f4efc5868ae715b62b2c6c281b9074e3fda011c60f0ec218249d780150cb6188c3129399004616843358d672b0a1642011c023121d005600a86112b62005422dc61129de2dc217dc063068e117465341a983522ff2157c7e50995005600a95b1002a060606a944d010336dcadb4015802a089c30782af002a012448b876103ea0184031944d043a372422580d101b2194404083470416157444e8187130a174a040c015055e08740fa8061289a372422591bf0ca20364068841d24e6183c30485fb0ec2012448b86af0cf24c74166940f004202040ba8dd90cce227c2e9856305f61cec0c0800525922cec1ff83a71c490beea808ab3030e1aec36c84c30a0e143c17d845b15ea52426ecc563287e0f8c46e8005037e22b46d9854f1bed37263b088d50b3b1c740c184038d4e164200ac0150253086cad84015855e0ba416680611b7210742258dc90806532418d8563292204a4a0480148253009c2c9876102521a74a5a859d08da0ffa6e4c2cd1b7210743b089171b924c243ff862106361abc45685252922373627184dd15153726157808785d207d46dc891701b203443b086af010e0ce41a3889d030d021e10b865101a2112c031817703021544470889f0ba6261404395c923ea0ce265fc61116e10abe54282ae96e31d6c3ff86550c4232fa542cd0705d529e604082128a4b158c9c18524855f56bc1574a4181de15fa374c76116e1149607085250a4e2c42157cdb9284603543b082eb244e0cc4157865524fe0ccea7d8220855f1d8417592271b720cc41a280d50896085c92d86510ec2182430788a50aa21aec9df944d0bf60c6cad68175083a1abc33c873111fe227c36c85d3070a50fc016846d096a143c157833309c62a8a199d3bf289a508cad6827114f23612157c74f05f61ba41998195110629041578a3694f3138c5308a8514de29e413383a7037240025b8cb710ca90bee3a782fb0ac9371e10d8dbda63a0baa6dcc7610cae196ca268db7ab4a16426d9c4d709c62a6a6d6c4e3270d262e34e945492ff50f43ad898b27561ffc4bf85c71179368e383804883f707eca3d4da181b203440c34ab39566154207cc7610ffd030607c80c09b3b)) (q (ReplayFast.packedGroup 6 0x2312484cbab1cc6242483a4bab97560fbc1f88e6c9757424c1f98e6888ff232425c8595078211fa5cdc3050c3e0ce25b1d5551ac12666342868d152a226c04787009173266445c4b438926126c77b4ac3a1120e8483e4abb91424e62541cfc116c6395253bd49b15611ac63ac86b08e8f0a5413f8f8085b70b7c16d8a8687773e0c7758289209502a6054806d1bde0da49e685850b7a1d1c1dd49938d16549a2f7c5ef132526561a2894904e2371c13a496f89fe12d2485cb69087e2d9a423c4752c7d1d1e9cc963883db175c0f6463b84e2354a302c283256a3ee22e3c7072a4d146e89d8b9b22d10ed6847847b018107b66a78f8e833b50fc9f0862d02ad060e6e09526815301b4b1d806d0a36341c03681831bde2a0c1318369298250240f6851b24f635ac9df82212bd2257c05383710bea1d940ce83610662484c446808f007e53bc05482cd2a0e540c1da451b950607b403694c11bde0da4a0495070306098c28d87590442089c18d861f0ef618144c28c9b187e171c6e6852b09a225bc3459491059a1ad2302d1ff04124e644ca94308a3707b4131806d1bde2a0c1108227156e30fc09994c106d25024a83803f1936171c31d8053130a0ce4295820b060a00ac9948cff22fd0ed699486050a36242c1da8d591fba431414591808c0b527c6e687470c0a093455d47fba75a087231dcc3f1b9a171c4b7851b2402567a0f6c06d03da341c6f7836900da07b493d8d6b277e37b40c1819d2bd20b344af80a70eca0d8454194c12812098c110833106e2023ca7d85f5111a33ec48587fb2b46181482a863b1f1e0a2c84c4605988229dc63341ed950633ec0368def06d2541c01f818304c607b43ac8221044e187c3bd86051bb11dee0298c9303ad187e37b95be83af1c340eb46058d3e579c9778c9e83db01b46f78a830442089c55b831b03f233eca6083692812541c05d826303da376434f82cb05730c3419c41ed86d2098c9df92b30b8206dc67d890b0c3e4224733907d21163e34840803106ce16942ef942b034e07b43bd878120be211c42e82b90c0a414433d8289211a0e04779461f9686309c3a38193069e1fac3e38abb0466187c30e8c4c95772eac26c8bae956f081419c4a83a89a37ba53bcbe9156e29dc5618a831d5e2aea5f4c4d917d2323c594954f181d37be65a802d0b2132d66f78cb520e537be1d18de1874e42226eec7651a0e21dca4e4dd985d6048c06183b520bd03ae07581749b9b527c94f83d51c95372609b87a09b8f4bcca6242c98eca1a7c1644dbd861a09da2fac5f50be21c026dac30d28b5361616d82df1515359e9e387009ac303fc1014d4f9df20a8484c4d3b93522a842228a9e92830d2434f887692071ab44a040c18182240a67fd16707c23ac267dccff1a7633ec7364d3b87da0f4c7324cff9cce42041f0908a99f70f548434ce98b1a50dc9594ccda1ea39ea653cca721d60e648784caf8bd621f435a4ca787420e9c8714b1b80722c6a5b7c435083e2dba642c591273203449c24c378e424bb24c1c7591305304e20293f525f92ff63b186ae97070d245c14bed9c9a3e1c1ed8f8a97370f6c759499993324c4c7364b7588be22ea596cb75187e137cace9464959b184c573499987b22cb2369d4e507920f1c3698700930b26644c282571599171e61f83b5184e171c21095a096ab49447aa4b2d87c2398a268c4d116591ba66d986e9153d2d2e48988d696871d1c61382e10769134624084d10a22095c59bcb3729162afa59bc4d528392cce2a891ff011d2cb693b8b2d04ae1442591d39716e900de0198036963700c401a8e3e8c7718ec7fe8f9095e350b4b2293fc9333266458040a98152257a527c251166e0b5c5274a5794ae2d2c16b8b548ce72cf45a98b6914aa19cc5a4412382465662099c90f02652b9e3ac8d4e95832bb4591832115f12a1658f8b1b09b2290a4bfc97f20ed2a0667b938494eb226c20c4a47912e09124e5c24b04b22ec24cccacd04922b724c2cacd049a2b424bfcff703c23e1a11dc1cd0475090e9e08053277e02ac12148cb8b2a232a462c4bb097214f423f423b84762312141c97f05360a0c784497fa1520a2479342859f323b3c1428fb28ceb3be47c7828920a5142e15c86750a1525764ae897f1f8a0f7c728497f87ae0f6c72b495d9ca63efc1f88fd492831aac43b88ac922b417473083db20b50b2617282c8885f0c942174891865e2452363c90f1121038e36380e2918b243c4624673832619ca475d4c9130922be25188ea9133161445745778eaa15da112c5950449223e48788988987243c44741df83be130a49ec431252d243ea57956091ab183430380152ac21682003c1b7000d1e860c487a08c8f1d3432340e38e6a038a467d3ab193d1d0e2f588c88ce718746f045d580321d0a2e3c257173515de2eb95c68a4b0c9c339452396a60b7452a450b8c1e0054ab0889f1126174a09dc52502762c7a225c5d50a450ffe14d829d1e350b6624982d88667272c7f3430f9dde3e1c144904e85b312646574263802a01b20f1c577276d00569d7801482470b640f14017a7e22e0200ac7610246184400a869f0692171c00b88d52b8a49fc32a86231a460cd4131430b826a4d9a131d3f103ab36d403541238246005434f8da9002e1d8446a834927e252c40ea844b0ca21c3413183ff0666) (ReplayFast.packedGroup 6 0x1b406a803b01521d144998cc906921d041a5834500a200541118c9b0266077c5b78dd71b262d3452b8a4f070e2d1c5ac82ab099e09e46c14133a78e02a600b806d0076247c111801700da035406981ef2c7652c402a865d00a2005401d838901521d94164836129c2341c19893b3281204ccad1847e826707a4485843316fd02a600b806d01aa58ec00a92e100760e2405481328447005c03680d52c7607bc00b94b100aa01b406a801500764ecc9cc8933233a2b0a099c49f026507be00b806d01aa52c402a859083db050428641d58692030c9ac414595a609345874133ab3e051453682491525030e07682d4802f0c2400b40a9933647fa00bc0c3265e030c0368017284600fc1c4944d279a1614a0391ff06e1005e061801706f6161c2de86b501524e2c02895ad284656bc036803f0712513411182ea802f030c33980a901865134036938b2b4e036402794232b5e00fc1c493c705d6197434f95e70976005a08dc6f3000e21f2061c06d0152030ca11813301b202ec0f6802d04c607543b1928f02360d841a683630e1236a433b8c0f1b8216bc3208371045209743e687ad16722c6c737411b818601b409981d50ec602a40f6802d04c60894175811b03de50c48ff422583aa01b40618133009607b40168349015256bc06c82630d5a1b4c94795a704421c245cd877b0c822adc59184e12b3d075606181d50ed601b405495ad089207b401682631b5226546a641d581861ad417587630d3e1aba0a2c2572b19046e2b0822502361bccad3411b836e49642e582250d7a339cad340c380da04cc08d814501861d9405480d906c208940f6802d057e04cc08d806d018602a40f6802d0eca090c6838dc101b20d84198965b281251cc02881d4848704cc08d814501861d94054806d01b20d8411281ed005a090c15fc6410a2108960db92590b961af4112424384c6030c054806d01b21d941b0811b028a04cc0f6802d2cb619ac3ce8225a4b215842c182248187051408d813300da0baca1881ed005a098c268869d2cb65154335868f0b06496406191ff1659046e0a28133015201b406c80d103da098c35a95bf27320bac1a287650d5e158434c869d23fe2aac7aa85111192093408d8bbd09b22ee20f4cd4303d607947b14145826601b40f6802d04c636a46cd84d0826707a4099806d0ec64a3c29e80a92b5a508cad780d901a207b40168263057e1a3434284a32cb6534c12193bf03de0d8c0a2836083df0bac0f78ca714b6567a121c34b0486291c1f188e90ac10afe3b186b509724e64af893c70a2907a603680a902661a7c6d483490892508c3b1928f0a7a0f1cad780d910d603440f6802d04c61adc35786d303d2326c4c28303122a368407f82bf0c82567a0f4c6850d1a0d245238897039a17d48dc413380da11bcaf481ed005a098c0f4826303da01b423795e902661d0c3468685112e1a2c05488a925820ce4ad348a984c607b4237806d2bd21d0c099868d0d0a02a406888a9148d1e769a6844e8e8711bc35a41e9987e329c59c84e303d2567a25dc2ff067111fe23f8b7709b6297223fc4e314c228d2237c4bb0eca01b46d48345015203440f6802d04c656bca1195ad089e11bc23f868d0d0a2fa444d841a88ff4e6423f841a88df1a74b2d95f1175611bc346889a8c83406c59c83a70732077480e44bb84c607b4054802d00da034417583491b36508cad6879d089e04cc3a195a70442023c25d8641133112ee25d8c848e870364369874319091e7622786310f3917d62fa88ac8f3b113c4b7841b0e0211fa1ebd0f50f3a33341eb8e7c95033c5c7d6828921412986528879514c1296e16f94fc928308ac761491594b62a341f083f31e59232659b9276918b2cfc11041eda84607b2454cce9132517be2f783c483db07b4184d5ad02e907b60f683090ce751b435a430983da4f342de85852b5a513401f939911520c241b882ea861307b405493cd271601442c395ad2b5e00fc1c4944d044601b2112c6f70d1d012e34f804a83db07b4ad68309118907b67788309044a02a4131906f182622e40f6430986120894339806c8487090c9a94673ab5e02a406c841d04c6060c3ac87050e0e1bcc464856f245a1584227934d05d61a0c2fd945501861a6cb16867291931a7ca2a86d38b721ab44a092312a4e15bc22f86f316da226c22746778d560bac1a28ddc83db2d840f68c5486131ad418482eb0eca1abc0a3906e86131a7c03682250152098c64f86af281a1d8c22786d327320d24068841b00aa0e4c09391cd1b4219dc060422381b203441a4869f002e3684a2282770612088a369cc1320dd19069e38d67080e1b4a112c2250c8256b4462cdb5061f19d41d3830e844b1904ad68224897712e425d88c909e6518a112c0c1044a36f2320c06d118a1a3434585fb0152034420e8263132633dcaa5940d0bd250dc6748d672bd2030c339870d0c821d8c9f08a808ce719cc5f68915052a38e2462d5ad00da02a413184bb09721d0c64787632be22312647d39901a2113c20d8055028e327ca0683932a9a2cea620d5090cda03c607880ed1a6a09ca607d2590ac2160c2c795bb0d1d170e2a585c297d31a3434286ab0da617bc44d88ad0e0223749df896f952a41ec85c896e975750249c4817f08360d662f783ca828b0d141ac83310289231625d85431196))))) (q (q (q (q (ReplayFast.packedGroup 6 0x513401343079426308412d8c6a85ff258c19c42bb84b654ea02bd16b152a015a124c51f0a6a30f211ac51d15f9074e0e9802f006a39520e9ced30062390a099c2a11f1903969588026816b096c57b4027802e009c07280b5068a292205ac0e5004e02d419c8347149102d605a80e5004e012409980d5138e00140e98332826703942dc80270ff502d601380e5155603940998027143a475405a86ab049102d6ab0803b08a602d450240e581ca04cc2c840e585d20392084ca8709c63072072c91f01a2036406a80630266009c072810906720d1c11a82bb0fc108d6013810906720d1c48f806301aa036406880e5026608d43f042bb85760bfc6d04235919613da084c027123e035406c80d1046a04cc1738307043a012408443078092035410e85ed10e606a4adf8314835306a44c4410982120084a0980c282131f04105827081cb0424072842d29fe00843a08733060e504a48fc923046a04cc01381b505ce287448f8339068e4e6483794170fc2252427187631401247e0da8133004e41bc529891f1fe508d60fa8235042e4e64120423583ea261c01d8219046a4d4c50e49878266009c10e820514ba0ba40d48986836b06d49ad4a5d83ea4e645224a1d802651e24c6c435083e10dc50e48f9816a10623a2cf1d05424452143c2871f81179e1a38270826704cc01385e72a4e4e620c1c207046905ee02a95b282671d1402a802714ba16e4099940d19ee23e2099ca5d02661d1401380d50b72018c02a940d1392271ca93818319ee0e4c0bd85ed27fe263252ec1330e8a018c0138acd05ce4f1402a940d13920e441c981570bd62d6c52e94c12c7e03ac8f98b8a959b04cc01382e7278a2b3406c88cb01a213dc5c54acd8266036406893c500c610b252ec0950fca14da3a2c745004e04cc1738a5d1557558446c89c694bb0154033803d0026232c13a8b8a860f0ce41a383068e8b051c4918055004e4754a9c82488e173cd414490b28493558422c87630d5e2974a0989c6804f009c12486130e16164457a845f2732113c6d1889a8e171d1439e8acc804f092430586130266009c0fa870b15562372013c249026607d40318b2d11ba2dd401381b10092042438387e0965b1d640a395e70d5e2b34382800511b20e9c227840519562d2a574c3a71bc50926ab0860b0c262ba43a282492ac22aec2294ae995d25584305861308b22364124c2490b212c8e6f0907295eb1d64a9493988e171d645ba928f0e160122455d5611b9e22aa555c19f0eb25214a648aaa95d355843058613048605cc5554acd8c16184c64f8da304912b0e0fa801695830154a9c4ab78eba4a3a555c7592aca32a2546c2511a65135e26b8c1c9507130c9f44a61ac7a15ba183c187060e1542519cc431465130e92784c28167577405980b7071d130e26196070b06519a529d02914a63bc24c2cfeb27f914360bb850c846b08d411f4325930a0c9252ec9c7068e0ce252dcab1135a096c5454a5784b6305a529d4e90db1293e3b18ca8949327244e34a47a49e4a748dc845302e256e2522d34d23fe114a2afd24f285a2a5211ec1af039208f42af4a05919650342dc962d2a96106a4e3d40d1206060a35cc6b901cf551407280e717f1266e95691cd27d126665f9832315f1135e5d7825118cd130e92796070986537c11f41d3868a0d1c0d4cae915ea06a20e8ca4909c6135c5224057a8a607440e9805708350c96588832515d526561c58d9a930b0cbc1918c02816b02c405a496f95ee0c8c5f7496da9f2114a4b2d27d28811a961c586a49297001c45d477b99ba1dea474c8e9099524d614d829d1e710f5689a83d51d39007e5908af91382007c58949338e5a24ca09dd1471d720f6c8b840e182760382499c7350e7a2aca493c08d018909ce13994c51119247e25c91f30449242e0198e5491d31cd439e8741156523666a3800481e303c413a4309897645ac54a430386060c247f1829f1da523561ed83f322e9114600a84510cad1436367850c8c8b0f941e9910c88a3191422848a980fe249a443c0e90e711e7600a95610ccd0e361c6838f0b1a46d2225c0150895133e34d84ce8ef710240c34743a21e44741ec912680ef01dc65646d9938e28144dd46d382fe358a35ec9650de6234446a46418c821af41f883f322051af674283ef1d0119f60c589b28cef06640c7899c8c8343b487483f51cf517d643585f488ef19bc23b45f58a7a48e2237c5bb08dd172e20d84528ac32a8428ac9a908622a5a27bc0c304e9017602e841a89a3005422844bb8c6212ea267c69d072512ee05b82468033006400d84f701bd12b60c99580893f0a7486d447f887e4a62237c4ad06f511764b68fa687c7030c13b43c784ea47cc9f5418183023514873431f963e30bc18f8c0687130f9c88943339b3e0e946d340998512429a012cf51004a125c04c42638d5a1cc413142d985b20cca16ac2d5158230cc1938bf286c30e8c7494309853a555a181c94b1f6d0b26443867d05910b56560832d063e302a164cd4122920fb474d42bf884631ba0a0c14101050aae22e802a850f44fc14590b084f3041c0818a3e84c71b64380425d85760bfc0c3424996ea172457342438c162b32112c2871269088e1118c21065e2bda111c32911b107be1f38a5283d30a0c7dc41dfa6822a0a054d42d082d005e00b94b100aa) (ReplayFast.packedGroup 6 0x188e31188dc8c870f848b4438b8716596a124c249156512ee32d86251285091e5d9824f1841016695684bb00b2091a2fcd551190515f631585f88af72c0415d89ba8ae34fdc9fc8c388a8b4f142a293c727a515160ed8381000a197c0378481096220a41d388d915d232ac03e8c128a075004109447baa7211be0298c3e88d71a8423d438994424a644fd42c181664de2155d43115cd0a46a2d829084f706b4061827b05560f8a13dc1ad01860b044a9802a84c30e246bf42018df222a20f8c72d057a179a0eec76505ca253a0ebc1930eaa175c0f8825682e725bc194831d15d5011e922943103ad010e3b391c302e60054ab0860f0c12293c23780152ac2183c30488a50e3a36dc2a8400b9266131a004d0d500120ea48654009a0ae09848048fa50086430c00487ab0ae242dc75d8f928013010c861827b1f4a321486b85b104c240240ee87bd0f6e2064a1c90bd1d764f8c20290b7207200e42f08dd5040239dc004800b242a140c273838d0afa12f423590cd09e643442498aa4808709ec7d28c8521ae098480481dd0a8a39dc2bd83d9216e010c86a86430f561ebc3db87cf1aae2cfc02380bb00cd190e64290d70af60f6485b83dd21a23e942d882612012077494696191e1915ee13d8fa5190a435c2d88261201207742bd8e6f00024354aa091dd1aad15ee64290d70f5e2164aa090d48af303545604545990a435c7d285b104c240240ee80312b6a1eac3d987af10a21dfc42c91d684f73e9464290d70b62098480481dd04f639dc6cc95b50f661ebc3bf88590a8a430c2bc894c8a8b0984804822b20724f8c7c9427b84c240241158ceb2071098686a905704f618f486b864321960984a2690b700a618d405d8459073642f42e89629072509ee86a8c7504f6513486b427b84f600fc13080bb0a8909ee7d2905721aa07ac2d590b719421ebc42c94030736430c85e90d5074a42ac8654261a0ae435413d90b7073642f4130802c84f7435482b8c8521ae014c7d2803f00d609ec2bd91d11ced15ee31e81eb073f16ac6cc857a84f743548658261073e42f2130c1f521aa415c64290d70c7a014c7d281eb0ba20e4c8ec93e9150608a413087cd0f5a334473b821504f5328e10a91b899271a7c3584c8fa55a47645414c85a1aa513463ac3a7216d15eeada80bf0f5a15eca054c7195662b2a2bfc359004215fa4c1c405194d1b2612d8e1f092117e636485f882371d6408d898298b3225ca7d44278e5a109a49aca090882314a3a2c9350e89310e2ab855518b130fe0fb8016987b076c00b405d82fe0172619d3a108ad303e8f993a926b915b63868ce4899b131c266856d0aa12906b2196288adb13d452044d18ada15bc3b38452889f13442274c0b875e1e0c408893c84af095c170835697eb111c8e3486990d21fcc3c4881527de031a5f4c061002d148ea909629287d0b6e16d8522806f2c6c01b436f84a255e41b74bab81aa08825cdc01523392e16110807b04160ce25bfd05b10523e0a5bcca8709b630625bbc03d0a89239629e846d11ca15bc39a949696eb0ce42a692d1237e325a54ac0b315292dbe308802696db2b4c4de824f15ed1c4654a841b02f205c40bf8ca30e21092635286ce846b08d41244153831602340a94b61ab7e578a0aec15d23fd2d66250963e8f731ee440547458e8a3eca5a6c5c925512d1e00a83148b7716ec01345c98b92469a59fc63d04c12cdea508260965b1a7464f4b03802a009a488c91119051c3e39787370e1d257e17e84f6884331c42108c82814f257c053837095fb05e4a8d961294eb161453a4af59fd256f2566cfd30d692b2e46883928a273bd47e0413b827654ac28949798d9a25e2488d511185d149e48890d71fda0a247af422d8a4e08b2555c0b30abd026604c8fb2954b0fbc41448b79efa3db41158f8c903f207c9e844fbac764672141c945116d07a614192db03d1020e27d808291ab23541f0913494f3009c1104247a55a091c25d94f694bb34249874a538b4e1a02524c5ab0b4e16947f646dd8c6e1b7233ec1890cf90e266be83891d2116a62d48f870b5641da238c02108e20aba350cd9b0d4128d60e2934c9293395475b82a11c85179e2f38948938f47d4a1649979a6e28f228dc945132e3b4a0f7c1ef0a35265e13f8f9e930f154c2ab855918e925f6308831492f722f4452874892e705dc9294963800e07624b0ca871542256612d89a880ff084c53c807f16f10f5656584df146907be0f783d492972bec1918bf4923f34b4941810b1a0523f65528ab1086226b2343c6870de61bec4a541e583ca3f92471d377052122ae9f288aa86031cac18044838ea6120a352c62d0d49211e090884681f3164c07c4899921e226246dd561002a265a453d561002a25823fdd561002a23f23f0d561002a25f23a0d561002a236a399d561002a25ca33bc76511c512ce0c5924088bb06b44bd4349869210b2011c2dd00450c0639b830088231d6469143ff8e821042163c6d3058d02a605484ba832b065433b429f838a51ea149c25313dd0a4614f873305222564766429185260a4476c429f88ba0ffc7d8829f1d95127e24f84b305260a5c7db449f8966127c7d54733852a0a3c14b8f288a3b023456845158e5a2e1227bc0c304e10926a6a8af6846b092411a8b02882b229c28a4333a36e10543168392862b)) (q (ReplayFast.packedGroup 6 0x9741238d07067609e426b844b16ce14b44098da906622d24aa78b4e8897093422544d7975e14b44098da906622e1caa78b8e8897319c29688131b520cc45ef954f180109e613c8bb28677097419d8c3d16790cee12e824701fe02fc9af81891a0e09e46d48ce10a1e30f45a7952f169109e6635824d16d509769cd80be828b051456442479542299c1268a54840703fc13c8a98817f112c0ed8247040618d400a8733122e2db426b824f065232fc4d48a1305ba1d449bf87ef0fda1f4c426833b141214cc33f889102b61bbc12e85dd017d0cee07f86350e661d8400a833b0d5e279c33c86850d1a34c44bf889313e247d450644d7840600545b689f70316091c050844b0c6a1ccc48b876106861ae460e95eb150e305407f855909c2136ca1d833b182e30641668bd111ca0454aa38c1a8407091c10182511542135c26d8c5c89af1f341018571048e094455081930896043c62a8103161e01bc19484df07ba135c19a819f219e07ec600892d17be4cec63148d58d1657c23e6c571048e080c1288aa1089631ac9bf87ef0f1e1f3462e88d509ae138c55048d59542433c0fd8bdf022a249458747cd8406091c12884db1541080e10184d70d73138c54342038ae2433c2b88a8716f2080c3788612840715c434e8247182a02942ac8a8708961d94101861389c2305a0fdc2e703f5080e6108763251e143c543894f04462bdc60d80ff031204dc10187a10cf22f4417393a6848f2e6422582470ae2299c0c98bb10eaa0b7430983530fe61e6c27184d70ec61ae23adc50f2bb51ae653384e1251e2ea4287853d175a2b4c07f891a8c270ca4569444b8896326a123c065122e091c166943a848f00544eb819700ca0d3465f8a67048e0cec5c38115277a1fbc3c7892516d915fe00a860f0c121d84ab08ca8871b10141c645458932126c32d447183922d7a213c00504c50fa679383e907423c7a1f4c3e91e3a0f7438e41e58f7a1edc0f243dd884e3c741ee95a70f9a3c8a213c0050092219404a80cd002e034c9d987c1018608921f4c3a71e4d0f76793944d074e3c721a2c0ff06890c5e0228cd6825308148dc823f038e1cdc98a8129062d0d2e76b8ec70c7a3b521a3c07b2ab2089a1a2c2dd1e1d0afe15f9592837f184caaa8996800b4f54002414988e22252002c149000a0d1c1a583dd068a06fc65b83db1bfe4ff410e434587ba0d1c6d3834502e506fe04481be87bb00141ee93c51a2238941f88d1b187a124c41443dd996e06fe2a281be87a71d546c0436b8092327c22f869b1176109a1b3c4f32a7a15fa09cc367027109ce00a827129c209cc07688d2854f04d428c83f529d5097607f8329054d039e07383f504ba0dacb21915c86d7035c07383ed04ba0fd475d964322f9097607380d707ea0fb41e9836b04ba0f74b0c915c87bb3aecb0c917c87a7461475d916286d70fb406b82a11fbe3aec7e7425d9e963aec79d40e79cb2039c722804507023afc1458cd71ce9039ea3682a11d7d035e1f483d907c2033c74e83dd11aa035cb0c8e4481af0a84b218ebe819f0fa41ec83d3137644ec00283dd11aa16c435c914f01ce3cd401a829b05120a5488890b321d60854336904306d6035c06783e304ba03c21b5c66d1b9e516c9ec82ed0eb60daa073c0e712551ae61f483d911aa26ec35c82a11e691ae61f483d907a626ec89d80050d7126ee1f483d307ba465468f918511aa4b8425782a11e950f761f483dd07a645f41f08eb91c4a1ae41f483dd07c23ae41ec914713764ecc8c549bb87d20f747ab82a111ab0fa41e98fdf07d20f8468f8e588c874faca1343e987d23ab41fa91710bf62354b0c85fb07d23ab446a83f522e23d047eb96430c8525d62b386fd0a9d0fa671883e901aa45a2321c2a122ed0fa67bb841d0c864b841e98f7707d245c48ca9177095e3d041508fd68c87190c1f68d0e8c87190c75949678a8a25d24a1d42112cd22d60d78c5884af064c12b4471802611c2343c1ad0d0d17562a285d48e771d744a1467d8ece2fd20f8c73d03e1017639e805c87870b9c00b403786ea00da058c0b1078504fe09f88b48b77063c33e43018e760c02285c60f0b75001e00a8006857b0af4285497f865e2d8a163d4bf058d08f61a5823c90e727245024313868e0c4a33bc1af0ced1d6e80d897e8d7b06bc43946698eb61af2311c669002a558439d872b0e6a1efc43b85b90b420724311496f87c24ada45ec8bd2bc5254e34595e2929f067c29e95da92871b2ca9f4865802a089c003821c8f271d8c35b804b192910060518137075e054c3c98811104a100439088648843189400a8d6e857f108421c82be8c2706240c5818d134d001e00385ed0c2618542dd86b48c27184c00385ed035e363a003c5ed0b7218542f681af117a1bec3798007289a009c61f42b1a49e07e415849338156223a1cac4cb072a132246cc19306524a24492485d8a8e009a3e6c3a51e4d1d963b287550ea231aa3b2cc1f0e9a3082350c48116a91676113859d0441196e32d8f39074e3d7232fc40525f9196e7ae865b1c92197c35080d50e3b00fc980465b8cb6197e7a783a91eb9196e76c80311eba16aca268f5f0cbe56d43d587b30f5e21443bf88590cb63cf41d08f5c8007215c42e88510f6a000c526465f9eba197c76c46a187423cf232fc1eb1df5196e75d91d71e89) (ReplayFast.packedGroup 6 0x98c4b0818f04c602d405782cd060e27dca3b87ef0fa60c944f382230eca03fc16195bf0cf225fc6988a0d0dae27c2120c18f04c602d405f820504821cdc161432584c60f0c05741798c12183c313890f040a4afc8fb8179039216842ae86710da1098e05f8017064a57dc48789170ec20f4413186b687a308e45884325800a1efc307890f122e189c3b08551040a2d7c0e491f684c7001405f80170f7e1824307890f122e189c3b085512c1a098c92784c3089e188c5274263800a02fc00b95f7031e0b3411181bf121e245c31387610aa21aec3df86090c1e17ecb06841d03f20c9433c87311922188c13187ff111e02cc1e8817102fe24ba192c0bf0afe1efa161c005017e243c16186270ec2245c2a842c384720cbc36d818f015e258418a80ff05860ce41f49545044d0b0e0578315017e081471882208473001411c818f002e02fc48782c3064a088c601820507d60c1c31387610f7e245c8fb85510c1e11c21f5c18f18420b3c0c6801518d60fac5514325831e005c05f95f7064a1044225c335025110460b98bef180229f40c682cf07d7547c08a87ef0f1e24921a2c6890d0624ca192c0bf2bee063c0578325068a2fbc12d8c00868b0cd435f86cd0c5e18ac18a8410864b063c05f95f712c203fc4f889f7066a0ca419242c383aa063c00b80bf179e2f8419a95f70252045c4f34239858608e40ea82f594e207540c780bf2bee045c4f38bd117be1d5407f80f90a32143c55b8bdd09be13645eb810f17b10ace0c68a8685470054159423984ce0c8c09a818f002e076c11c815f015e02ec159818901fe0454169836d05464d2c15a871706a6306408786128547099c19181350fb61f5c3cd87d10fbe054469882a30b6a0bd2159c267064604d405f8a8715420634167951f0fde1fac3ec87dd05ea0be40fc871f26a606dc159423984ce0c8c09a818f017e0b341a28a87031a0fac3138aa112c2547c3f58ac30fba08e49a943eb831e02fcafa8961158647fa1a2c2cd04ce0aa41918135031e03fc08a836d068a25f405f87bf03120b3409a83eb158604b49a9878d03f253b21f5c18905da0fac05e8cd3143a09c21f5c9f72a3e28421a2c97d017e51bc192806f0d161d642c0907b0afa243c1a2861f2bc50d1634596190b7e3672192c3e900de1a2c1b542c3864604d4176818f067230840ea8be1059e099c55180ff022a0fa41b69355298e1d9400a8d77017a284a0eac017017e0b9c0e2869f10c64b8c0ea80ae831f005c9cd801705d2063c05741298156243c09441d58156243c99a81c503aa081c3e0411f859e29c207cc2dd198502be05781fd017e4bcc1b180f9023e2a845518a7d147e41b454f411f815e0d8c08f84e31619047e05781fd017e4bcc07c8363002e0b8c08f8bdf179e2f748368be0823f02bc0fe80bf25e603e41928363002e0b8c08a84e317fe03fc1698267017a35d49aa8cd4822f2f4412d8bde815f50c40028017017e02bc0e29335266e0914102817f0586287439c40eb817e307c5ef8c01277a099c3f787eb0fb21f74a899339294d02be057844b01d60c6c4b080b5067203fc08b811f04b62f7c6008115026a099c05e836d0e36531a08fc00501fe2f445f7811504ce02f466a8d750eb2221a08bc0b5037e112c075831b12c228444fb811713ce27c41f5951e815f112c05f8205257e02bc08f429184ca325a08fc0bf249e556411084530986513487740eb92c202fc05a80ff01d625dc08f82230d7e05ca08fd35b07d103ae00b80bf0e7a03ac0e29335058a4dc426b8205023e00f414840eb817e18c44b080b501fe03ac0c8844b068a30545e8855901460d0408a936d026a04dc5f78d9118350d162258961016a03fc07580bf04b60ca45ef83451b160454aa280bd262a300226bc1c5266a081c45140eb93ee03ac19489bc81d725844fb82dd032628443aa83530fde1e3c07589bc822f005c05f8115022e279c14f8a0a81d70d1449280eb022a045c4f391cd141502d658780b51379112e5798cc305ba25621e8cbef15ee30743f38c20830700840c1433b98aa295c5044279888610a4503425d8a5a0f42123cdad1839051634e833e81f3284c4d489bd13e257fc07f80f92a5e52ec4f3826510fd03e6287852d19c2283a05fc0bf028a1da41238611066e03e432a95c50c421042123c24704ba051400a8a131766092c5b5418f8c6a1ccc0c7425d848e09e4271825c84f3091c19d844b04f2097612e8a5488972b4c1258ac884f30cec05f824704f20d8c17282cd034248cc198831b01fe112c5c38b8f0eb6553a225c19104962d243ea8b4e867702fc123827906c60b94166814524660cc418d801513ae26a44de89e713e257fc07f87d484f3051400a8a0f16ce092c5d7425d828a0054533824b1351091e0a286350e6602fc0c7c2e90ccd051605f8145031e28444e58b69048e31aca5c8c67161e062c296939106ba0ba4550816f066203fc60094bb2a9e099406e8bde848f063c0a28a1113962da474780be831f051405f818f13ae096459e82471d1e2eca123c18f028a275c12c8b3d017e2b4c1238b8f049b0cc41ae4247a0da52e45d7418f828a02fc129824d139a26f4123831b06620cdc4f88a1305d21d3409a86c306c6283c0c787950a5a18fc44280ff1351091e0a28253049a27341ae80be828b02fc9cd8145017e))) (q (q (ReplayFast.packedGroup 6 0x494a5c8bbc824b29a42968879107a0d749088331024a2e42062c475018a2e740a992af000a3384287857307f606845d4845314d200144ec930715aa0c6cb014153976a2ea400289d9018a2e7421b8a6903424c7c5df81531782153436a415399c2143c0d08a69000a27644968ad5177603fc49381370f0a48440a9454d818a2e74670850f000a276421b874d0c022b54493878910ce4a843a688830dce19e4b1440c5800a276453481910e020d3c3f98789091603145d4808d15a9122e00289d9086e2ea223ac6d714d10f760138226868b1834303855c85ab0eb49544005800a005a153caaf01fe2c7a11fc02b08ea201a117c519091507b605581c523fe4f0c39e82a682530b741678a7281c3030c0154005845e00141a680e1063604a416a81ed068a08fc0e288e2847f02ac8ff823f000e1c3a1a2c34d063604a41a282d483db0c6c055886500c22b0c06a863925c21642070c22f01c2071c0e480ab000a0d340328063158615340f68007286246e20f6c0ab002a55dc01583dd06724afc10281ed01a654921eec06f002a0f74ad38af514ed153605583450d621a6444788bb265e16fa0f6d2bf040a18ac473887d0441057607980ae81c308bc002834d00ca02ac11f8205000e47fc317873711324d340f688bd067205745cd95a701c2448a28cc203160d07b605a87c100c60184055823f23fe1cdc39e934d0a32067c8df80ef03da15341a28bfc8a3347fc9cc83450a9d0a9e0308063170108be3988bbd033e1c44002834d002a1bbc5df875514d20b745d482a715aa01bc07f83e9045e518419a8b910eb61462117c2dd045e19e4b1486d48e63001400a8a69177e0b745d48439291e2b52388c0050e030ca456a46ef95aa1bbc19480048ddf001400a8bbf0dde2ef45d4895b15a91bbe0028a69032600545df92a30fe2217c5d48435054e55fc30d8bb50892548495e9068854f001400a8bbf0eaa29a43008bc115aa01bc16e80ff07d20a9c19a8b908bdf0bd436585ee8daf138c5de46d589b62ee2368c2671dd1001600286c5a736005a185c74d272900160328b9d151600142718c2e824b0c8c185401989c62a2a002d63b182e1d8c0cf80ab1516005422484db12da30ac34e8a4100de34cc00c84cd000a18ac9189398803302acb0384c323fe18e410280192b09001634e94092cb604840928005112a245235ccb830bcd0a3614686b90cb61afe14480088d730a2c48242f9826a0be21b3d1fb05f204d458e4005800a0d9a139c00504e5092600282488d4f00143624201800a080213dc00504f50aae00282aa8ce30014454466f800a31c2005c0050015011e00280468cd300145654667800a1c4232ec00512bd13de00284f680ff001403f463f800a1dea121c005048511de00284768c47001433443e3800a0f8a00cc00500310d6600283588c43001468a40c3800a030a2f7c0050bdd187e0028b32857b001415e44c5800a13122eec005120516d60028da08afb00146484571800a2aca2aec00515cd156e0028b5c8aa300145fc4537800a1a9a26bc0050e01134e002892881bf001406f4471800a2342225c00511c110b60028876882300143b643eb800a14da1e8c0050e7d0d7e002866e867700144694325800a2df2077c00501dd0c66002865c860f001421642f7800a156a17ac0050aa1061e002818685870b0c270835e85872ad42698aae85530cfc2369596854b2e8c151c4e314c90a4613e82951e123c041cd8f02848f09f414a8f0884270a5c32d41fb800a22a410941d5832203220ded0cf03f5063e0cb825b0c36028c43484908307225c94e4117a6061762075c967002d02fe2af844e816b00440c140af831e02d407581d515c62f445f080bf28ee1fac3ee80ae817f0754151818f01f102be15180eb03aa2b8c0c480b517c2063c5e88117015e005c05f87ef0fe61e3c3e9879b037a2f3c10292c10e5e0b7407f82a9048e2f5c33f9375054a0a445ed42a981d607540c78bd115c60a8c9c08924837b1e6c05a80eb03aa2f840578ae30546045c05f8017026a4bc40de81f917ae4a74397824709b62f62151c0eb03aa29c2075c117015e00540c780b50eca005c05f80eb147e2a1c55182b3059e531c15187ef0fe629f43e987d90f36081496093530e5e06dc9ce8a9b048e080c54c867f26ea0a941488a9c848f02ac11cc6c72be103ae0c780eb15ee062405a81150552045c0578017017e03e407f824704721f6c3c8812c848f308457b8bef0672553c1208235129e091a075c115022e02bc00a818f016a1d9405f801703260b5c1a987ef0f1e1f6411c892501d50906101806f07b908e6487820525824d4c39b81b72a26099444e8318822f02bc0c78017017e0c6c0948172816b02d40c780bf002e02bc22586db047203ae0b98015017e28fc5878af715d6064c16e81152a3e099c3f787eb0fb21f74a8982b5036e1c7c17b9352816b075405f8017015e112c5e782f515c502be0c78263016a02bc36d8238815f00140758263031e0c941e88117044602bc16680b512c203fc08a82c30e561cdc120833917de22341338d770179090639b818f017e1b5c95f82351836026c2aa8dc881d7098c0c7832507a202d40c582230eca0c1c05782cd002e02fc487947704b61fb442682c312c21aec39b889101d60cec12086d5039222b4adf43d1831e) (ReplayFast.packedGroup 6 0x1b3a0e0c2370c7209bc01983f3247e1ac40e0826f046e18e41f983fd06f211b42d682bd091511b62aa84f30b66314420284a50732337a1bcc0330b5a0fcc1bc87fd106a18ac3fc87bd1a2e0a741458da51b0e47b449882ed1a4e35221fec2370c72070413780330b5a0fcc1bc87fd106a18ac1508d17046e18e40e0826f07fa1b8c2d683f3057a11b40578d5e88db1c9c2aa816302d21c6c2a984f30b6631842b4844708922c2c6318a0d06e62d941d380af1a3a1c9c94a939108190ff601985ad07e60de415087fd106a18ac2aa855307fa345c2798c5118ca150c63043fd8b5a0a8415e8d0a84df09bc32a81c10c7208dc24c810d07fa3314676862b106a216c14e888b05160fa4665893119a50ff611b84790caa09bc24c810d07fa11b475d870088db070431c8075046e155c2a986e107ea18ac41a885b0542222c67c942d08da1cec301426f8caa11e40e08639046e09bc6f99627103620cc3158df92c320ff2137c6550c72155c2a98ebb0dde4cbc137965b18b60fd437387018e1e377a373c5570aa61504373426f9d7609bc9c4872d11c909be03a873b038218e404482370e0209ba387c3a11c4d1c062ab844708921c045058a2d0c0228aa380c72702c605a438d85570e02317c6278c5d0dc214f41b98e1d1a2e587cada4701811a2cac3008b288ddf15642aa85570aa61bbc6218c8918e61124513808d16491bbe75d965a8dcf32345938601011a322c00a8a288daf15642ab8c4f188a1b56202965a88db315c2368c5e8c07180c62946b98ab2154c4c3846d18dd195611b8d050542336c14593111af511e60e082370c720f8423c85a68c0715542ab855318b611b463044798ab24fcc40487732c4e214442b880d0f6a1e041f085df0b5a1c9c0b181690e3611e432a894d2b6a0dcc30146559a261266250932e88f30f842ac93f3101220d4b1187732c4e387468b82a1021a33b20e0c237090219540e084992c5e57346df41c1890218e411b847909321ae4b0c86d51b6207042ca8d2d1ba51b562ac85ad19b11ae62408499093a4cbc66d44798d72126423c46cf87e648fa35cc481265d1ac60578d648d33155c2a98c5a8ccf0f841f98db08cab125411b453980e615642aa83df2c3a14e231cc0750c72372c33386551bd20e84717466780ea08dc24e849519e65864714465580ea18e46e58ebb1c0a08dc7178d210caa1eac42888190772589c1ef8e23265e1284714465580ea35b231cc0750c5f0e9c717462b87ea588a303c63d1ab516ce2ac85550aae311c624846d1889169e0578d5a8b430bbc1de85b309320af229cc5550aa60f7c29c450b854232721fecce30542342a03ad44d00e90d7e22682a105e10af61ed83b9100a495a03ac0750d6901de1cc8dde80eb01d415e8077046e142c01380af0c120ff430386510ca60d7c24fc49f19490d7e00a95610c6a18ac6e285a71a0a00c40f58a4d0f561eb440c876f2c4e36ec1af85a10b821762315c0af0c270fc4306c3a71c4d181e17783b107e20ef21fec3fd077a0ece1d383b287fb01dc1fe8ca500ee127e1d38cb888eb15c412484f90d9e13d423a43fd857a01d428580270c12194432980e9015e02341fe448b874e38021fec5550aae154c1fe848b2be23222245c0152ac2293a1fec55907fa57ac29e8b1287fb155c2a995f1164d03a600a95610ab2155c2a980e907fa28845148a1b08da15c412484f90d9e11d62e8847487fb0054af5853d142903a600a85590aaa154c51795eb143101d615e8077046e12641de8ca507fa1ad401380152ac2371424582171a0a34fc01888390f56214403a8db105420a2c66d80e91af5122e11b84991b2e0a746824479890e36ea1fec237093258d215ec479057a08da180d0af06210af6ab0830119f903a632986510a1617ac0748943057a1ae42028f9a86030ff4a2682a1199e0a746aa8297051635446a5850b004e03a418086090ca2194c35c4479846e005467e944d004e0a5c6a8407780ee122c11b4077843601dc10c8d1d0aae11e42a38027093e151c013821b08b2114c919924f146215363b1960888f3035423c4077846e01dc245c21b19fa0a746aa4077843211e4245844f249e02bc32986510112058c38d85570aa6086c30786090c22153498b8077181a32347088b2680ef0054ab0857104921b3c2e880772ab1153600a85550aa628bc5e2824f049630ec1ae8b7a891711e42ac85550aae111c245962918e5122e308821b08f2111c0578219011215640b1871b0aae4c5cb148b15180a384463b4479846e086c178829d02090f662278f9b0ace14da11bc2371c6a51346e883a71c650ede1ec83b6846f153466082371ba20fcc2454237846e38cc30384791c11181e2a68cc107c2122a2a6cd1f046d122e0578d7088f33aec1d08dea88eb45cc333440d8aa630742ab8c190aaa306c54383d18ec6239430940bf8a8202fa06bc0d7230502e61e88477081a114c3139589017211e216fc7670ca907f679583a11e69054e2be8ca8824b27cc4f48a25144214b4a9740c5802e03140028065024a3fcc65f8005024a2e744ec8a6917822ea44868ad4824b00144ec8a6903220ba4a5c835d15aa07f45de833101fe2f042968b912a5e35ac5c440c594d2031409282dd1739049609280c514d20b7c7478b40824b031424581251b0a2d02092cad51782)) (q (ReplayFast.packedGroup 6 0x3a4045806b00ea15642ab8553161a2c9c58b88fb06ee2c7c251868d2cb658fc1c584050a19052e31285b90ca6182423a40e980d607042a980e903ce052c3098b0c83cf070400a806b0aa6184c507414b8382023405782a90382023413541018ab2154c58b8c4b011a286a074c08b00d601d42ab85530202052c5868b2711f6020c0f383770782101c2dc8b1f01d2549c34382488297040400581c1029608dc0578d69029a333a11bc06b038201d41f8808303ce36941e085c68203002c03581c10ab2154c58b8c4b154e08dc1f8810119d90aa60a68d6884d702bc0058cce8297002c0e0814b029e33b211bc00b00d60dd42ac85530d7212d463741e1811601ac0e085550aa631841ed83f302ef381420280df873237a2005c17701be002c0f0808300ea070403583db07e63814382854e83c3037c2a984ef02ef078406f800b00ea155c2a984b10956020c28285070e6a05dc19f8c5a83c3037c00580750aaa154c0f084b1010631820f0c5550aa6037c640806b02eb0ddc63040df8016022c03580750aaa01bc25884ab19c2020c0ba8447081a02bc06f8a9d1886318c8e6826b05ae2f6a06fc557255204ac06f8c5c82eb002c03a806f0962020c2ac855702ea04ac6234175801601d403784b1010615642aa8c48810701ac0e083db07e237e2008c3db0915002e03780830016079c04580750aaa154c255801102ea078411b8405098e132439a81770a12318211bc08b0106002c0f38075095600440ba81e1046d09ae68e872702c60e9c45941e18ab215540f08405189204ae472872d025507862638515099105d603585570d32317462193a901bf33842ab8c19015e3474393964902e60e9c94a40118106002c0f385570aa600440f08c5a8023020c00581e7011615642aa8011088e1d9c4728c488023020c00581e7011615642a98c4b080a32f40ba400b8106022c03a85b90bd603a400884ab01be0054ab0826b11d2002c0b784050ade113a135c06b0382155c2a981e10c26316a0f0c015011607042ac8557088e0bc206fc0750bd6264a008c075011617ac07485b90106037c33592551e92078427f8501009215c4203889329ca552c008891e81bf01d404585eb01be03a62dc86fb0ca6185206fc06b011601d404182a9080e037c13585eb0b7203a438386f3009215c2074c08b00ea17ac2dc80e8855317ac2dc896501d315f430a40df8bd6022c03a85b9088e1124a9395610eba1bcc42182f48107022c03a84b11b12020c20280df088e03a415687050bd6549a074c1c100d60fcc04586d7090a376c0748e2081bf01d4258806b04d6022c041840500ea3624b2d408380ea12c46c480832cb60aa2041c083089e022a041c08b01063e6c2b4856701be14da156c62f00d50aa603585590aae31b41bb8c4684d7155c2a98c5b06ee31f211bc5590aa6312a0f3c06b03820fcc1f88e2883c312ac33588fe81d30e6c035408b876601aa039cd170a72342a035c1051b8a01cc0e0808b01d2372c2408dbf077a01d42ab83a11b5601540f08db107be0ee429c880d19b61ed4255803d1b7601ac23181db24be34120f0c5eb080a197c1c6844f078a1734472812b8e560aa2074c5fb04d5022e0398dbf077a07041d08dab0116341401880e91b9604ac6d883df055a05340378cda825721bc58191d481d301d468283bd02f60fd418884052156197c8f08d2f0b1e0784ada87b3106e08dc6cb868f0dee135a045c3a11b5601cc1de81c10ab23634074882f106221443b7808b1b9616949f98db12156197c69785c103ce181c2ec408b877a05ec02a8dbf00ea16e404587070df61bcc311804912da19a417a866f080a13042ed8db1283636ea045c3bd0256194c04540e9877a0e846d5826b01d2194c095426b838201cc1358dbe81d30e846d5807301d20702095c1470d6d03a66df83bd00ea15542a9808b0db61c1c37d8d9712da053c20282bd0a75022e03a85b919ee50346d893e124420f7c5a54073838201d42ac855506be372c2dc8705060236c4039808b119648c401385db1b1a0efc40488210d1e01d42ab8553090212c4272812b19b5022e1af8dcb03820ef403a844b0b720de42f48d5b015e37143298651074236ac01681db10e234046dd8481096203a466d808b08ca34149f68a4c86f30ef46e280152ac2194c03a844b074236ac238889e86bf07041af8301877a0c041b9c40500aa0f62188cdb10cce0c421afcdb10cce3414188c55927e6214442b880d0f6a1e04393816302d21c6c2d895b5129a0dcc8ef43019b560bce1d08dc485e32c54623808d142d0bbe3cc9408857b0f7c6d842ad8772472c9ee426f87ea02ba135cdcb07ea169a11bc5550aa6053c372853a8383127c082d46d00eb04140e080751932142c11b4075820a01d40e08cbb04d608dc1378cb10cc20ab424084af2c4e32cc40c86e110da294c65c42adab9a09aa0e0cd1f038109be086826b8382347c082849e84d30edc402947e838308dc08282ef05e20a84226828b23d20c42082c1c1046e01d4156826b07620bc41378269092a18ac41a885b053a222c145810505e624c4188426b838208dc03a82ad05e20af404485a104d609bc13482a1089a0a2c2528300857b0bc4137826905420434226426f84de0ef415e83b106f212bc1af437985e20a84037844c857b0fd4246426f8066) (ReplayFast.packedGroup 6 0x113c2b485f502f2081417581cd23ed015e31395b7002a55840ee8d6b0b3e1d2c174854b269a13e402b41118ec20054ab0858d24fe13a4491876124fe0054ab0858d0b0632a427486272b6e08ec22784d102e21b1c08882ea8477163c11d42b5874e419208bc1eb0b56045a11dd34d249e08ec0e482ea82a7182400a956103ba56dc3b0860f02a50ab6196882c84df390c79783f31e99095e12b946d046251348848c3d04de347c743426f9f62441c2d580352b6a1eac3d987af10a21dfc42c82ad23ae09ba156c3a1220d09be87d8ebb21e508c635a82ad1e22590c77582311c7a3c5415a826f1e3108c615a8f1513223c4478c83ef04610ad6a268f11055b0e9c78b40b5816a2f5212bc6790d6908c60578eea83bb0d145b841b9837221d439282b683af1aac04186830d12225a09fcea9015d03ee37a86fd05e9024e04984e3147d024e5868093002a26f4af58b05085628fc0c880af23fa1e0c40887c7014603ec588813f15ee167c6b58ad315c6104c2538b0915920ba4910413f947e02bc3a893a5059a0ab207dca3f09c2136c583810f1611024e5868a3f161e077404980fb137a2c3c57b875505c2064c057856b03ae248456981b7269a2c1207dc1dd15ee1d5451f82570fe2217c2bb90cf1609024e5868a3f161e2b2404980fb04ca08c416682e715c6099c57582d1147e077457b80af095a1fb4426819f0ec61a74867928f0a1e58a433c813f0de2117c49695bb115e5254ac282f4827f2bdc4788b110446572c47686bb161604fc42387c0846308c426d8a3e81f72c3c0ee8af7147e0b7458780fb147e0ad457181bd05a10ad651f81dd15ee02bc25687ef0fb24d2c118d221161103ee0cf8a3f03ba2bdc3b180af059a0b9c2568ae30fde04543ec934b056a2c24348871f219e4a3c28796290cf2572c58886f108be24b4add949504620bd2049cac9161e2c344de8093147e1d8c27084db160e23545844093947e110c0ee8af7032623bc47980af16220af416684ad0b121b243f78167013a027c3c7812d005e03ec3b8877d01250af65888a3f0886077457b8763015e0af456982ef15c60b5c2c484e109b6026c5838b090d8e5822177d4b705a3136c58442bd947e110c0ee8af70eaa02bc05093a5055b0b5c0258ae283bb06840ee8b1110d62c1c2708a3e83bb48cc18d94b915920cc45758ce10d86143c15692430cf219fc0ee8b0715c614f41688b0b1d5e58a458442ada9722b242b9841d06622bac361876b0e9a02bc441887b11021e243ee885f0bae481c3268ad30c2e186c582864f290a28fc0ea89bc8553001c94e42778c6249d2135c0151c6109a65a184971ddd08de3b08450845f1cd434e86688427394471f82891ce1079e775827d1dd1078614a8212838302bc5bf4177a0fe22ba0b4c2bb2a8503d60d885b501a2036444e83e281db03fc19483e8804319b4a2287090dfe1c1c37b81b112a61a240bb870d1126226c44b802101ea4734ac28335066e470413b801301da0e0c012822102d21544947800511922cbc128957481eb03d48f6846b169a11f2010c66d05fa50a401088b482ef0cd469c4175804a08ba0b4c3350cda54ca0b1c0152ac2224a032c22900ca225a0a6cc3d0a21052e0fb805312c5002e00586dc820b002c3d040bd801602f2080c00b0f3d03a600587a481bf002c3bc408b80162122041c6ff0dee0bd203bc8a109ad01d6927877480e724d42198437144100ce0198547010101ae3b086ab085a16e400a95610d06224c2ae4033802e19442bf844b002a5584304889f122e13a40fa8ac10ba5004617385e6801700cc1d9800b0af200cc00883a71bc900ce008800b00ea00cc9d98daa8067002c0828579077900461cc810505e5002e005839900d5002e008808b001601ac1d383731bc9002e005806b00660e9c678403380d6183403b803300d607042aa855707e205345838b0b02562c22019c00b00e601aa008c00b00d6004401980738936124c67640338382004404180df077221443fc800b00d616dc0398cc4802301dc008853f0a7a143c005806b0382037c1ed80af074e00cc24d8cce8067070403583db015e01dc045803300ea19e439387230ab209a46228c570c8e111c62a40df891601aa008c1c100d6004403b808b00d6347439385590aaa058c0b4871b015e3124223844918c628341d3878a80ef01ac2aa855301be05d42aa855301be32042aa855301be01ac0e08c6107e201dc08080e880ef022c2aa85530ab2037c63c84050aae3224035807500ee128cb2d410181be01d42aa855318c2379c04140e98aaa154c2ac80df03c231e206fc5590aa6037c625855718b6079c074850f011601d433c87230e3604040a5840b02ee4b448e68bff17ba08dc2a08c69064e1bac43d87dd0493099c17c423780ea022c07485570aa6037c62d814b0ab2312c20581770202153c4ba88c70d961a7438c4177894613d4260897505e9052e2ac855301be312c4b880e9011601d40a584a309ea153c4ba88a10aa6155c62d869d05e9052e08085590aa6037c625855718b652b417741018aa6037c2ac8c4b0aae316c074808b09e61b5206fc1e701d2022c03581c100ea155c2a983db07e6023406f8635002a236c0808a29029605da06fc08b089e070403583f301d2022c03a82370782101491880de846f0704008806a83cf)))) (q (q (q (ReplayFast.packedGroup 6 0x48455089a90dda2a5c057809307a61fcc3cd88c1153203940d28a9d0d9601dc39d41ed8126069c543832914e21d7405786f1033e05240378203066a29f413986d0836304845508a9f087e024c54f81a7150e0b340578e2b1532043c6d941a7866e0484057922d246634ec0c3c459003905261208092827301bc1644121824204e419b8139002a18441a34139824204e400a869500d904e60908139153e06848d88015124504e65518121002a26a4198809314fa11043ca412182422a7c5438015135202bc2208139111236cc5a5869d2bce4e1a09cc121153e0b343948db2824300544d48121088e2a5c20e8139150e065c05791fd235e1fc41a781418652024a090c1210cad04e6166879c824351343b080af0975046e1c3915481af1adc34e86e8818708bc357407d8c020c2a03cc017006a0b34a1e807d068a01e203ec2cd287a034c03080cd0186225203cc095006a0b3406a801500fa0854b278079002e00d4166943d0076018401580d3019a07fa03ec017006a0b34a1e803b00c200ac06980cd03fe035400b8035059a016c0fb8c8f00fa00eca1e806103b2160c405811b0436005416695e915e603e421a893f01ae18f4686411b8b1a160c00a82cd043e046ca06407d802e00d4166943d01a60354066801503da0c0403cc2cd15e603e421a894480b700ec03e88ab019a018406a80d3019e50f40fb802b12ce016ca1691bf033a0c9409082c080b7323c02d88f72371016e02d858d0b2a117453a814080b700ac1e48b5b2c7224ec02d4035802e00ec03c807d1156033403080d501a6033c09c84d3006904e603e80ef112a164c2cc858b0796202c28081872a9a1642067c0d303620cfa01ac0791156035401a801d075219d201ac07900fa22ac00b80cf168e07d45ea819d0176076c0578035086a04e41d490d31e12401c81b85b1251a08ac59b413980f222ac00b80cf006a2d1c0ed83a902720a247a94139815e04e4650839707ca0ddc3d591611032052209cc2891e6a4ecc1c1403580f201f445580d5002e033c5a381f517aa067409c9049208e3fbc773863d0b8a00d408b413980f222ac06a801700fa033c0fa8b4717aa067415e81db034e0b448bd902123063d2c33185b10bc24a343d588190272455c244814885a301e445580d5002e01f406781f5168e2f540ce82bd03b616ac1688ca1251a3cbc9d98d5285a301e445580d5002e033c5a381f50f560a247a681e51dc10af678390c7200a432481a803505e220e20cec21515e105269e88469097a139c6b993e0819f03544c8835e80f338c400b803b00c2035415e819d123201e41be91c90b16052203cc0d500f232d406a80af07c60fbc06782d087df005442e42bd80f20af21f1d0f721d5033e0679175079e453215ec0d52a0e005415e854709f60b4215ec0d50b2101e615e8e3101aa164400b8e3101aa01e40ab94c900c2033406a8919033a034c01d8095112a03bc1574079802e38c415e83a700c2035406980791232067401d80d300c2033404a80d5168e1cbc65a928b25ea0fbc07783e311290fbe15783e38e82138c46d407980c243bc0fb819d2c0e055c20b807929b90af61f1871d2392162c01d837d057a015406a891902910f8e00b8e3101a602549d991c90b16259c19f8d4c87b3126c11843c585320a5c76b43c193d610fc4f6411f983e110c4fb40f9998603e408f43bda066325c1e543b988ae466c00e41d783ae327a1dbc5f7027d0ece641825b185d0ec63ac86f70d1225ea1d1c209047900e61d1803900623a621d1c90b1f810e6e06c84d2872b4e64314862d11590e2e0a394c109960af21c1c3a91a850de60778b850f810dceb1c8b9a86b700dca26802f963639440178ece8593080c1f44279859202ba10cc279189a10ac508414f8bda02bc1b98219042e398482c837906b641840a7809286f302bca8b905b074e418a1b9c5ed2ac213a217bc2f70f810d263a8964b11d90c1e174801684e709cc05584f682ff46fc2fb863e809351b41c581b5007e4cbc1c58383002e01842548049072a05fc0b7830680930e2c00b803f00920de41b980cd01a6259c1a486f887170e2ca26839b2b4e0c0a1cdc383071b1074b1d8b9a871751341a343838706347c1bc438387064e641bc9621007e01249e685850716015415e802b0fca1c74056815701a60c94902438b809258e450e88f887074ecc1bcd44d044d0c5e057801c826750c446e409987d218141d38098803b0074846946d1645007600e81331de500761bc801d062e32d21bcc38119690dce2ea896686d301bc699823086bf562c1d183a921d50d6e38286b4868b51bc4b3433f8f820334061431186222ac41288a8a8623001452d4301a41e0d6c3978ca285f32554699825b14bd0bce641843b18a90bc60f287aa85df02bc5438aa311be2a72095c53d02550bae03783e885c3023496242d78eb21602168d08901ae02ba14ec29b053a196a15ed3cd0b064f8215bd3a927fa2bf4283423b8ac2105455484251369078e21e8423137d07768c38eb7015e34f41fa9181230a58640f1908d230e18f475b80310742456c1b481f5204607362e2811682f300ec11341118ec2015e313927f02a60054ab0876124fe100c02b876124fe0054ab085dd0afd015e31395b70ec249fc00a95610b06163434d8749195213a408880570476) (ReplayFast.packedGroup 6 0x2f5c08a812c81b705040358c55059210a462280ad083a0af460b800b0326001430e88d7033e005c4b580af25461fac3e3806301f2036c1be81b7012a1644119803703f2323a07cc0ad083a067c057806301b60df404a80370f820bec9ac80f88593001446b80af003a11246228141014a0b220a0c2bd0282305a164c8d7015e00742248c45057a305c005819300d6315495187f3102a486c039d221189d01ae00a8a0900d601cc21595eb188901ae15e8c1700160b7400a8a09057a305c00580af12d6235caf58c450146136c2c48c4f18ae4884b15806b16e10af600b82bd2972314a15ec4e300150ace21891fc8563585c0494269968609a483a4299874e434a146ca3109b6505a140ce731b32432213dc18d0a2e1e9a10dc21b233105a62bd8169138909ce8958b95049e27d203cc0cd01a62254077807884db10d420f8aa905ba30a2131c72d0e6a1cf435482a9029509261668035130229e2021c03d2655009e18a8027289a424483b8043289a41dc01390910926098a021c3f104d639aa013d44d004e092400e8043084256da124d44d0e0a009c83b826b1cd609242be848104c741dc7c78c3d10510926044837507e20f9c1f9801d212e009c5b78651210a424426b8f9b09f2111c2a541dd83ba11042218abe83bb26d421f89b281e33f8c0ee801c8013426c8c78249231e09b4139801701b20344031806101763fb41318ec1231e33443d9877f0f5620641d391511d7645e44a683df10161ee4997918d0b0e12f424084a1231247349e880f1001109ce8c783a70742454438e916484c7463c131953900aa09b61d0916484c7463c06a82498752461a08cd43d117503f614680fd052e046203ec18b011a01f2120cabd018908be3a1864522420f3c889421fa7fe00aa10dc8272555080e4a8942c83e70c8c12441ed883a0dca0f3c5ed076d01a6197806882ef128c0bb41b3802a098a0c7c423031d060e4878182829f1a6c35b40cf884a053a01bc0cf002d00be01b802e83631a2c16b418983120aca0d3c27b01e106962b682f4814f49ec053414f8a3e10020a4c2dd11b104e6166851a8243243c458411985020a6476440fd8cb6002413f828c81534de48b580a881af0a4459c40b18c0214bc04fcc372b29027609b8692811714a4a8540778e9e554a005c1211542002c54f80af00ee4e1c0458a871546024c196847e81170274049800b153e01dc551808b0f2a0cc453e409d80162a7c090843f1541022e409808b00162a7c4d481211a7601dc5518aa125e6299c91a88790125022e53e80771546002c54f81211a761e54049400d8272024a005c121154201dc551874d015e0034543800b1352022c533832b02925752045c08b0242002c0578aa11352110c00e8453001a2a1c03b8aa3146a4ccc9278a7114fa07e4190848f0fd61f7413394a68117048400580af154226a4221801d08a60034543819700ee2a8c3a68a550bae15ac533934d036e0b6c4a3400b801602bc04584492a424b8465a408b801a2a1c0058a9900ee2a8c0908aa1015e2a5c214801d012614cc8cc832d0fda30f44268a550ec6067c03180d100c24cbc3538ef10cf2490c35d853720dd0036362800b15320484550807715461d349198093066257fc2178a7c8017002c0a789a903422a1c0cb80d702422a8403b8aa3015e024c8cc832d1a562a5c0068a67016e022c94a872102422a840579333056229f2045c1211542175c35a86c714a900360d08a8700ee2a8c04980af2332053c4d4812102922a82005c1a1150e053c4d480d700ee2a8c0908aa1015e0b3424886ed0fd61fc454b87dd10be024c196800d00164aec94886490e42299c04e8a54801b068454380771546024c1968763059a035c0908aa1015e1a4439292950bae1abc52a867905ce0bbc53888e50d2e2a6a005c1a1150e01dc55182cd01260cb40a789a902422a843768a9709221fac19e874d118202bc006800b0c6e0e54177808b0a7a1aec36f84d7212900360d08a8700ee2a8c1668093065a053c4d48121154212443f587dd0fde1eec3768a97032e035c057929506de1c84533809d14aa07cc0d9800c813b0b9c9998a71049229f2006c1a1150e053c4d4812115421bb454b80771546024c196819701ae0dbc53380b7015e4a5430c86170e4217fc2fe874d013e1d8c24887eb0fba1fcc3cd87ef0fb2200c3fa84810ac622fc46193a50d920274006880110461ea41b2867b07560d4417784e5070a12fc28780b108361994aed826504da05b453e82050779003603b8aa3117e230c3e2800d1baa046407e92f114e2148453e869f23ea2a7204fc09f274906860d09391002d053e0a786c5150d053e049814f067a0d340908aa1034a112454b861b00ee2a8c3a680af056646643f58763129e4a3c54e850f0d820d2404586790d221aba0d2c0d7062d053e03b832b1545035e20e81211542110cb1d89a880ef005c0d38a8702422a84057807701260ca495280d713520acc46086731a562a5c0a48a67146a493c9a680f9029e08241d19059076216fa0a4c443021f1fcc3c4882a81af035c0f68a9f09ba2a6408786e881af069c54380af00ee024c3ac83290ce6035c54f86f1037a2a640a4806f04060ed4763802103cd035e2b180d680ef06c43ae812105ce07b403b85430d160c54072d2670d5d01de0d38a87059a)) (q (ReplayFast.packedGroup 6 0x1ce068839a800b005c07a939b00ba018403180d501a203644328007035e2e1419c802b01de188400296472859017606880d9002e134c0d780f500c2018c02e8229040e00ac077807309720542039c0d901a206bc00b806300c20174103802b01de035426980f5265e21ac25b8865017e1c0c061405d80e6034406c8017000e06bc07a8063002a4ff402e80ef0f8219c410780e10b7e363a070c80b265e12642c1886b198e55342cb405d80e64ff406880d9002e035400384d31a0e03d4031800510164cbc2c2886b03f6113c02e8c9e800b005425c8f5500d602640028915151a22e2039c1af002e018403180d101b22274039820b01c103d600b80d101b2044408c8d95029e06bc030801501ea0b9c0ff943100961f040428671024e0e4c2cb40f581a203646208017022204646ca80f528da018406a8183034e41bc099941f1225069e06a8017022204646ca80f528da018405781a70cbe507c2a780f2834f03d406a946d06ee059400b806301a2036408886a716720a240fe418381aa034406c81190222370400b8d95273603d4a368061002a001404c806b0452076461f86ab0d5a04cc188825109c6136c4888c2b089215bca0f8633099904ce837865f117104460a781af002e4e6c07a811928da018c06a80d101b21a3408884492bb61d8c8df84b10d8e04cc45286bd0d6e16d41738b85188223ac480906f167202bc48a828902ca366414c4133802e04449cd814f023251b4030858d041a507c0ba41118d0a1a340a781af030650c40889261026622b20bac339035104ce0d7801700c2018c00a8597041e087c9f041118222060c342814f002e05d409981c9187e005c031806123de51b406a80d101b2072c2e881a70822035a099c14f035e005ca3680d101b250fc0998c4104022ce417b829082eb060ca18814f035e005c00a93ff0f8202140ba85d10b2d04460c18481029e03d4a3680d50382429432093e302210706a36801703b607020c1c0d5023251b400a8017029e2b0c1ee80f50d5a1aac0d7939b170a187c1ca844e82eb1a94227413385ce072c099414f975603d600a81190b72001c013801700c203d40a78183281a076461f414f8232005446540f5802a04642dc8cf7002e009ca1e800700c6035434f86d3058e19b407a41198d0605d400b80270eb2053c08c417581b2034406a801700c60184269868b0d121a0c97794ef111e219411083350dee1c249fe89a302ba03cc0ba80ef1f9108be1398b8d052609cc5fd418187ae06044c1822f030219041eb844f194e005432f8ab7281908be320818107ae260c2f1411d823a3eba115c29504fa3c2a10ec205192d08666c28a5905ba2d5a0f3c545227e127479741bd837a28f41678a38837b0b741698ae08207040ca6d41598b9e05620d9c0af146614d40b441a3845e4854130419389c2002a0a9c1e7044105467aa80048277026451081250276301c58f831f0766021c6178dfb0fe61e6c09a8a21032e054407f8aae827702640928c2f14420ecc09d80c50142110c3aa8aaf05ba4e9209dca21024a0ecc99983b8824b06840928a8503420d345458125058601bc07f830704620d345458d6b09b20b4c5f1412580de04940d0834d151603e404c813b163e03fc18382311b0a0b4c5b98be528f60b8c0db80c50bf2110c6bc413b869a0062092c1a1069a2a2c07c8a21138204ec512806f12aa054c1f48193143e0cc409282e52979064e1a68ac482773a3c09d4153865e270209dcc3d139d026600b80991862054c5908e8f29720d746438c8306621e54604409982760262088c6b52c86329a04cc111190e02645588b2105ce01bc52f8be7065200a41f48335181104465588b210222288c486806a82a74abc08882f3144504ee16e8ab08223005c55886c51862064c09d8111190e4dfc3f7878f09c6136c6418c7f037a2f9c590811528e104ee55882dd0d8a30c2088cab11a0e30c416e8d0718622c84035806f14be0ca41f4845b19061d7455884db251e31fc3849628813301bc52f8230810f02340354029826a0b740c68329022a099c1b683530e2a1c5c01481f28107020c19c407f804e1ad2019c1c910c202ca013c315004e00f400a9348804f513401380810629009e18a80152ac2054c3298651289a156c44f85c1002e07d408886110c6a076c019891705ce15fc50e835b11ba01fc8ea950900aa0bb48fa886f010e12f401381b30276085c04c413b8902068c08b813b09461c2c65087ab0f7a206410c90c127a245b210cc3db247a397a0d1c48112ba128cae78f691ef63e647df8fc30456207c0d54027802e0c5431a81db004e16a42ec88550f6a29341d38f868133054c18a857f00660d6c00a95610bba170400b82e90c2218d404c8223034638e414d8bec834707a41d381170509021e1c795eb0b8501fe00b8315002a55842bf85dd0ca2237417480330c12184404384270432113c0d186a500fe087210cc3152bd604aca1f411182220c520e4c1c92699054e18a82190ca2054a10cc315256202020a4c4370431050615a906a825b015433440f98b7606544e140db80de25541184073866a494a035c06b18aa036c5048443057a305c3aa80af0016024c03982cd274a059c0a440738016235c26d807281b70af460b800b032601ac62a8755015e036c16683570fde1e3c00b851905ce) (ReplayFast.packedGroup 6 0x53044c280b5285a4cbc8df830d08e60adcb0c8574806b02ac35a401b81561ad45f480d301560004002803525c24f349cc85830b1656e444a801b03d900d600382cd006a029c00040ab800e0014a368cb4814f3e3c1d28f86812b025486e8027014d025604a83e9052a3ee2053c2271a3e029a04ac2cd002e02545bb81f6814f01241b09124812f2bd404c4095800e41aa041c4b123c901ee17e822080f300543b3865880bf3acc1d3805d9d663a641d08ea500021c7202dc08d01a9010605d8148806f0f04220844317d5006e00d93ff0725005600a9561004e100a004c02703ae2312003c0070002001400480ab166a2e6c00b80bf00f649ec00a80af2af610d42198beb157e2cc40148c108013001c002890f012a025c004934d249e105c9bc82c100be08243f28b5b07d500261c68000800f1b140008005000e0054057843508660024013805d289a1644b0395212af62afc16e835e8013001ca778001015e107c21984350d8a001400b806100c60054110800904f2202c2de963b2b7e4e6463d95e32c72055c5c287b9047e50b2004c007000202bc002801700c2018ca6083a9073a3464073916106fa2d643dc40078d8a025400080af086a005c00388a701d6018403c80370011001e04a8037000202bc21a801700c2001c3fd807901d60026004822503d24ecc1d28284800f034c04a8037000202bc21a801700c2001c05684d300821d0403c8009044a07a419493b3074a3eca020c0d3000e02b42698001015e005c04b8041035a162ca1e805d10160b3407f80351dae0f94767404181a6001c05684d301da00260698007015a005c04a87c101de018404b80050012541c48c82af0665002604a8017000e00dc069821500120ce405687c101de018402d8abb067202b404b80050832020c5ad85f309ae0102041c005015a106419c80d307fe020c020c759018500263e080ad000a549444e83bd236d001e00a8001015e10d400b841f16321f845db806100f2025400080af083e10d43f080eb002a2aa4614826d01da03fc10a82311d8a2b0c4a04001821a001400380010072010499793cd0b7a029c25080091a4a0fd44a44009800a000401c93cd289a4cbc05384a1019a16f400482a11e99033672a8fe107ea3f72053c0050072029c7ef83a107163f32053c005007251349e68585014e16f42d1932f090200040e98c3d1cde1ec442580cd0cb60c0c7a3866105161a0414086db0571033600282a101e10106003800500724ecc04a8001006e354a003c375021a044401d80d3002e03345f480950082001c0d681f5005603bc02d400786ea30f40888041000e025401b8005003a005c05d8bd5033a07dc16680351fbe3db445b8f7d1fc203d459f4041800e001400b81170082144a08bc00717d200140d680790a25001e04a8037000a009c0038c3f191e1642088c375000a045c0138110822f00141ba8591002e30fc08b8865000a53041ba9607255a103ca9083a71d6634641f88263098a2cec8be4117800a0dd41d381ee82230e9c68c410d800a0c5a070c005027e001465a40dd866a25e206ccef100d502fe318859a8103040c153407b8c624b02022c32d017d010e300800a80632bc452e40018002012401c4001807200045618030800330f401c80010702408c7b680450516335c802403187021ad2000c07b021a00047ed8661090e0dfc7f08043070229242e2801d27ae1764b0c88531fba212c2764001808601ec1c0837f1492011400e80010c7a335c14590c8800317142ec8117109e000401887b7288e0a2c66b9035042a39ca03dc37f07023f8c03d80f080870e0403f8381010208547ef918523063accada87b1109604348bd84870cc20a2c27690c722fa12bc02140819fbe088403dc017008304440fb40398102164400e803900824bd401390e70986085c887828f1f81010606c803900820074013813f01ba07d405a40418072164489d80d91d3202cc06e8229003a439c14f8fc104be0d3457940398232443c7e0803905363cba01cc0e1023201ec1138039008104667e080e10b22007406c813f044217249fe830d060a42c413e828709ae439a06cc0d9059a00d47e040d99f82439c14a827d01b23cba07ac1e50f95038601380dd03ee3f0407080271f82439c147910e81c3009c8738591052e0a5489f8f2f0e0e24744cd40dd8b2200b400e40398b2203d4a1880e102de03d401c801703ee4fa406e960701a600740ab81190442054c18693fa8233005c07a81f72c0e055c2e8943d002a32ba01cc0e101a600e400e8fc1002e076c89d8a4d0f5e1f3c05d822904ee2cfc154913c81eb03840698039003a3f0489d802715864bd40e6901681c3005c7e080f501c20446166803481eb44ec7e08015003a3a646f694c119a20cec2c89607187e017412492d722790386030943d00f103668f490b081ab109499040d18142094c3c3400581ea035400280730d6902fe29a809e80e7009c110405d804e30fa002c0d101b2134c002932f002e03d49cd805d000e06bc06a80d101b201cc1bc84b680e7035400b80f50d6a219406880d905ce1974002807300c6202c2c1939b00ba126405f865f05fd02fe06a801701ea1ad443280d101b20b9c32e8d4c80e703d406a80d92bb6148cb0c8d4c800b035400b80f52736017400381af0b7e01cc002817d149d))) (q (q (ReplayFast.packedGroup 6 0x2662023c68b0dee0bac3458073010a011c3ee87eb0d9a1bdc04080610fee4a6c166821902be07ba042c0470fba1fac36686f70d1601cc042806f037e018404c82110eaa0fa40f78354808f1b2c36686f70d761a2c0398047042a01bc030821107d2072c0f9836704fe02140e7806f07d207bc1e19058810b1a243458759010901ce0398124808f1a2c36686f700c2084402386f30e6e497404b406180de0182023c41d0d1601bca8085630d1205d436586cd0dee1aec39a87590eae08441f4804703960b340f9836706a609943f98841042e09ec0768aac842f1a240ba868b150a2b944ca8cee808f01bc1f481cb06ce07cc02381cfa9a229ca0e5ca7f01fe2bb2023c265058a072c0e78046810b09ac37987370e6a57ac035837b010908566178b1f00de03b45574211863a0ca457641f383e64d5c58e420f863a0ca451d403b802a00ea01ac51f0069016e0c5805a8373092c0dc408b8872022a105c0c525a6308a02ec05d25c200e2103c0670039076e033859080ff052c03f41c9839206120a5c14b0c1616e401381da829700542dc86150bd206143b193ad2a96081c0138a470296005a103c027009606120e4c02706c5061600b8027030a52646b580150002064c271819c830b081c013867303ee50c40e486b50b7200542c893ad150503560c282dd05a60352103c0150009061e34e818683ff004411040619a6626641f4405180ce07fc01c403b80a200ea000c00100c1061600081848407000411741b3800206ca100c051157500ce028803281f3000407c411f8002047a0ffc001131904ee000813a83fb00047ec40db8002036a092c0010249077600081dc806f000401b41e38002078a0fdc00111f907be00082f8836b00040da40b9800202e20f6c001047506fe00081be83d3014465f4169800205a20f2c0010711076e02882aa83b3000423d41d7800216ea0e9c0011439007e000801e839b000451941c980a2090a0cac0010329070600086d8837700044aa41af800209520d6c051114906a602888a0834f00044e841a580023fca0cfc00114610676000941683270004500418780a24e3a0c1c0012a7105fe028889a82fb00048ea417b800235720bac051102d05c600089ac82bb00044da41578002274a015c0510055054600089ee829f00044d24149800227720a2c0011371050600089e2826700044eb412780022752090c00113bd047600089aa823300044fc4117800226da088c0011429043600089c0821700044f440fb800227ea07bc00113e503d60008a1e81e7000450140f18002267a077c00113b503ae00089a081cf00044d940e1800226ba06ac00113c9034e000899c819b00044f040cb8002269a05dc00113f902d60008454812300044fb4083800226c2036c00113fd01460009560809b2f0c5d2403d931e08ac08e403b8ec20132018c25b04b22b1c15d8635017628f40188aff09b62bec01d84e115f100ee3b193a102e208e2018c25b09c628f2008c0011c61002601e868d0d0a00240b180828013002405680108013014401f803b000201b4a5c91d52ac200c401386ab09ae548c0a08009012100c600091db24424ab48374011810600f4345868d00a200fc000806d29721d8c50e95610022476c02592210d6e49141469509255a22940ba821128d500460418051007e00ec000806d0ec628748ea802703ea135c008952304422914057808f0061020e01e80012ac20e54229403d80a200fc01e800100da020c0bd943103ea02d483794b9017e032c22940b58e6e1cf4a5c846120de02fc1208d33049e2552041c083015b005416f408380a200fc01d803d001e000403694b90ec628748ea80670106576c05680b5015e03340fb934d004e06ec48a40cd95861e4c9108a9481974d340dd40b5800201b48ea8a1d0ec6014400780670106576c056803f007602d426786b7004e22e4061c19300d502d6028803f20dd02b620490b9034a1c3426b817f2372052a041c06700a200fc01d803d001e00048ea806d2ac205c42b4808304d201ac84189091826090c43940838ad21d8c0578083080a133c07980270d6d020ea5c82f9017d019e000845280a300043b191d500ce015402780ad0ad20c6405a80270d56014426b930909fa0d642e54051800202b42b4956100a21a34342839502c630ca028c001143a02d403682e72a12009c03380ad00a2020ca36805528125054000806d2972558483780bf05f219f465f8b75068d02fe0fe8399074e3cea05ac00108de019a056c00123aa5564a36800100ce014402a940900a601b4a5c8a1d23aa07dc01386ab20de1d8c2b7816d2ac205741ac80ad0cd65054346804d02420a32056c10b275205d2055c0491311029e000871c810b03ec2f780f280e709ac00a8e9680c7005446740619aba061a002c00508b100d60c684f104360cb41f092e88037107429e9630800f04a454582d317a5000600d8007000a00d401380010d46029c67d4001806a009c05580170002006ca77807303ea018400294c1000e03848df85f7010a02d4a169521126e1674031854f028a1ba2031c0850406032c0604001800a0004053932f279a018c5cd940702ad018e9e68585265e006c01a802729de005c039800500c653040cf964d245e19c4b0c84a1126e03da053c017003600d401394ef00e602143e081f5000a) (ReplayFast.packedGroup 6 0x175c96782448063042404880af015230541598079183d00a61a080a1012604dc07481010f921f640dc4025826e2f441a08091104a037c95580a3075a0c2460a4021801e024200cc0690125004e1739498801f006400584370022003c0038b2d0062017c04681d0801f06fc01080270032001c3ac8029000e01bc012837d193e003c00984cf03e23532012c06f000e00940058011086e017c0f3808d148500960378027000e1cec1668759004a0b647aa85692c5202e2012c41d001a0c6c5218a8b00760094005403b83d20c42018c1e9000900960ac85310a3e2ab2010c0070d69007e00387591eaa1a840f3940508ee04f4a4680048033001c35a807f000e1d64072801903d2008400082cd0a1e150c00f841d001a0c6c270960300d5007e00f84e100d500860f48019004a0082014c54301c9009603f8007000a1d640128c9f2b7e499c2a1932f025a41ba012c005000e58a2010c093003f10dc00e8019800e018c00c84e3001a0c6c0038335003e080c0c980ff0042153426d819e8043005c16682e7017a04540d3401f801a0cd400c8007004200948ce80b5003e06d40e9863a804b001cb1480b303b60dd4057804100ce0234af9805c804301fc00b8007269a493c0e38209047a07f42df401989c600640f4816909b600840038b2d00622ca2010c07f000e1cec5968aaa803f005c00387590d3e532a00ccaff03d2096c598400d86d6001e00c9431001a0064341868902c60194003868b00de0c1c010801f04d1008634593ca803f13840ce40198d164f2c00c84d70d1601bc006800703a6038c01240198d121a2c1bd868b13160034003806f03a65054012400d8d061a2401d800d003e1bd438487592c86019c0d482f50d3a006402a8988801b007c37a87090eb2003417a81470155003600f87050e121a0c344868b02fe01bc1f480210a7e00341bd81a28043001c26e8102803f1a0c344801f02c601940bf86170e7a001c01481bf008e0ca4083832300b614fc03084d501020084093806d023202ec0a88343026e0ebc05281770996044c079842308cd0086003810706521a24341801f02fe1cf43848021010a05dc0398c248103007c39e87090d0605cc0408c18810b001c08383290d121a0c00f817f0e7a1c240678021186a02060bb80738996190c4b940619512032c00580cf151d016e0238329005206fc3418689003e058c032817f0a1e309c030805b15250186270800680b72a440658a650ea60212023c0070d121a0c00f81630052011c2708a4a808f024c3418689003e01940b1816902fe078c10340298d061a2400f873d000e1a2c56682e90052011c61e83d4808f1c2491940298e1248cc191801f1ad61a0c344873d0d162b34174800700520f1c02d8c3d008d016e45796332cbd011e52884df16a100a600f86830d121cf43458acd05d2053200fc7090dea135c3af86890dea1d6417a869d0e12001c00f831d0652020457784d5041d007e37a875905ea1a7426b870d0e12001c344868b0102007c4a5402186462fdc0678bf0803f0da40de832309aa29ea00cc6691311001e3458073008e00640a5875909ae1c343448007003e1c4c010812900de08c4035802904d607bc1dd402986f6060200fc0070d16011c00c814b0d121d6426b870d0e1201ac00f812901b600a492e90db087a0262014c06b002201bc12b8cf4803f02041084007808e1d6400c84d70e1a1a2c039800706d1006634580730d061a243ac817f00ca058c04c81a500c2143c00c801f01f62be46118a8b086200a43c1881104160e1426d8a61185500a603980fb00b601aa00fc68b00e601842878019037e1a24341817f00fe011c3ac871300420c6c0328163034a0264062873d0eaa0d543f587c7003e0434088817124964c140db81f90ade05b40b79331059603dc014810a803f1a2c030850f0d121a0c03f80470eb21c4c18d81630132019406280a1003e01ac21e82e0803f1a24341817f00fe011c3ac80610a1e1c4c18d868b02c602640398b13003e13ac1fa806a80331a24341817f00fe011c3ac80610a1e1c4c18d868b00e601940b181a50132031430b86db29e20afc09d87530032021c1aa810d0fe6028469440878636145c29592a5252a4a443f987eb0b4a20543e3808702224c3440e9304810f043c95240198d161a0c3448163003204ea030c68b00e61a0c344806502c6069404c80c502fe018404382bf027603440f24087812e018434580730d061a240328163034a0264062817f01da03ec611818b014210c404380c709661e0c09a813710222fcc616893d0a7e0b52043c68b00e603b407d8087012d03b604b80610d1601cc341868900ca058c0d28099018a05fc0c692a50fe61fac3cd87c701da044498281f900de06ec1f4815524e20084097933101ed03b604b80610d161a0c3448163013201cc03281a5254a1fcc3aa817f010e48340ad81fa812f018434580730d061a240328163034a02640bf810d15f22c4c00f81970eaa0d5427587f3102a24f41f0806a80c31a2c341868902c602640bf807300c2043457c8b1300d6063c16e8a42810b48d42b2406186361a2c03986830d1201940b181a5013203140bf807f065203ec6118431010a018409d408581f604c40358c2d1816016a040c70d05ea0c4c10681ac80c348d447a40478d9a1a2c03980470422)) (q (ReplayFast.packedGroup 6 0x3c00580230082585c2958bb2804705042968144801700042b18185001a003c020843f0336585442287f5004605049bf800a804700040208563030a003400794e72415003e00380dc801b0104000843f0ac606143aa834d008600ec0068759000e003c18d8145026a01d40628581029205ac8e28517107652443ee827f23f5000600080930082008c12d8197069a015ca7392a30fe61e243f7878f0886011401b8040808b07540b38924804704cc000c051069a015c0008121008a025c00580410c02138401180c509b61b04077812b029101160208435028a18040c680448003010412d8001008201441a6805700b2031401b804125be096c0cb860129ce4dec56c84db02562b5a02cc051008210f412d8197069a015ca7380b080a30d3402b804100a205040428bb3032e4a8c22187f30f12249c56f4057802a003c090405186360034a7340478a520ac2020c06500a2011c00a818500c21d5c02c80c5001a06c402e831b0082027402b405980ce0144023801509be0182028c05d00ce01944868056807700ec2718a6e8077010c36180210076019409381950642022c099403b8042066401d806900ae10ec03b88450fea4dfc033403b8332010c3618563004200ec0849549011500ee190825b120e070a010c04300760084537806700160684535906d146d00ee01d84e3002e06847478bca8077010c0d0803b0d86005c07c805115b60d7418d808b0125014602181a100760144090807d175d014619386c301161e54222813280770194030805d00761e52021c043034200545cb8acf171a018c0ab92df171d010e5c984e314c500ee21d844500ad00de5378099146d00d604882d3006d00c628e8126805b0dd405f8b392a120a241cc90ba804b051c06b8ca6803f06d40e9801b28b600f200dc03b1f5e00948844013aa121aca005c02d022e01ac01a80e70ea606140058013010600c400d801f082e047430d81612ae2053a00dc0510086006a028c02d0042045a00dc06b001600d4073843901a6075c00d80eb00de192a021c02d022e034c01a81d70016006c03580e70f4620f4908883b104a06140098083001a001c06e831b029e25bc4b44031806a0012016c06b001600d407380d303ae004c041802d0fc60c6c0184035802a045c0d0802d801601ac300801b0026020c06980cb065a00d43f4806f0142047200dc0130106034c28b852101ce005408b401380d6010c02880d3005a045c197806b0e9a004c00d81710342032c037800b233218043f6884d2949006e00d804280a3026c073404381a600b408b832f00a2039c035801301d60684065804325210146035802d022e004c07580d310f220fc42f8051090603c2028c0d3005a045c00980510f2a09340a7405181a6032c03782ac805b0084035801501ce002c21c801301a6032c037802d12ad004e0058013022e01640a780d3002a075c073806b0a561e8c028883d02e24844466405982860f32028c015030a06c2009c0d300d61b6c00980e7011a002c300853500a2053c10e92f3040a070403f80cb037e027c03c924f262224e402d8f4d181e14f40dd405181a6002c29a806b0c02023400980e70e9a08a42738ab903f20144095853d01c20164927811d00b6046a028c0d3064e14d40358daf1106203c3a68601157207e40b8837707f20fdc04480710bca06ac3e18777077e0fec02892b104410236069806b001602343008535014318c405b806b0e9a034c92792bf03f22ae40a7401380d6026c0698013055a0284065401381a60284065807900260972050c0d325e61e540a740138026035204dc4390015026696f800a80630d7400b402d8636003200ec32f1b85005600e80310ad246cc018801d005a001cb14845f00b6080420e8015005a068400780f509b605c200ad32f002900c603f8030805b01fc2a18030803b01fc00881b502fa57ccb12932f000e007401683a91a31007600e813f02a60f2a03ac1070459007ea168074802b005400f4051802a0142026c0150099025e00a81b2812300540ee4037802a00da046c01503d9021e00a8a78810b00540e64081802a2bca03cc015035d01ce00a819e80df00540ce406d802a05ea035c01502b901a600a8ba480cf00545364065802a0332031c0151729018600a8bc880bb005456e405b802a019a02bc0151761011e00a8bcc808300545e34005802a0012000c015000100ee0f083c51fd900ce05f8b39051242b48594031800e2d82016c0af01b100a61ec8002802b005411b8db9015a00249cc40038ce6416c1af8fa921d601fc8768ca7005a07dc855960721ca0fec00185792149000e2ef81eb00064f3a012c2a10461008619b800c80332de40848019002e0b9c91040198186024400781090256024c60d8137046a024400c8b99014200a200cc1090ec600c400c81090042047c60d80af003a019c012855e8063002c1e8810880532f44111810500150096048800f1842024c0c485212666493c5f781f9041214940198d3280431d9c02b401997a204240488b53018604ac60d800b0246064408a802100522e6400c87830fba308460d8093004a07e410292f117dd006601887970212030c0958c1b0016008400c8c208063002c5a9812301222f4408a87bb0212030c0958191183600a45cc80af006210748fe80c9182a026c3188447183e) (ReplayFast.packedGroup 5 0x2e06d4002800305d20b9c01381d302fa00fc05381fd030e013c00392ef0002005401184db0049001e6a6827104ea0c342c391c8800b00bc001802703ea074c0be8055028e00ac0c18179010e00143569429003a0c3a002c02700262e2a001c003000e52e40048021006a0d7419881d3036a09c400281388013001c1ae8331039230fc0be805303b200c4110858d0b0a17c433b8036800f001c03f81d9044d001e03f8c3f03a606d40ec8221000e003c008808104e2007c005801b0e8d001e03f81d9044206d461f805302fa19cc0168007001a0ae43b1922101fa19a40048590800f0cd40038c93006d003603f82b90019000e00180188037002c31e827f00350076057803300524da44e38984802b00741d080148017002c1a540378452140a019c00b03bd00c61148370805f002c59c40018d8e0002016c229011d00a60058548804b08a40394023845201ba010c2e3000100760058f8e8037002c7d0401980163eb200ac00b1f1100461028000801f0714000400b836a002ca36800e801700440058015017d002e005829b1312005602a8182801f06d4007401180fe002c113400f80160a740248745074e0252005c1b5001651b4005944d001e350c06085270c7a005432d828b0032004471d4019851630f41cf401585421afa009c3c300f609c2005c00b060e002c00a800f036a004403f80870026006400d83e507e6017c004800480370e9ca3a40198066084c0b28b4507c20fb41448f2d27c600e2009c07f0b5e30f40178e6f061e001c1e18ac303a6004c41484811b2a006496b802d09c201541c8934d00dd00661d38f5a80272d1496b870a801700440da800f0015000e1d38002801730f403f803d0b6200bc73780190016004c96b4019877609f414a8ee8802b003c0da8b8a801f074c007801100fe36d2007c07f036a003c0e983c304e20bf40ff400f83c201fc118801b0542003c00183f300223a1a009c07f0026000c1d38e828027074c03f8295002a1d8c02586b70026009200ac06d000a09ba007cc3d000600a4414400d80da0014141400b848e2a02000c00b00024d7c0104001801a0004532400d801e000400c800b002a01340348ba70e9a049c0c884e1018a14f456880310019003e0008a65001e136c5cf400f8002049c0058a6503221d8c00c8015009a01a45d3874d2c6215bc02d8ad1006205bc03e940900861014954800d803a2e82005c001054a003400b835d00160004151400d86620082005c01700022e8c1268020800300042b18185001a003c0058023008200dc0238ade806f00042b18185001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29532 : (runProg 6 (evenMask 217) (s29532,get4 s29532 0) p29532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7322,(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),Z4855,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2001,(R Z5677 u102 102),Z2001,Z2001⟩,⟨Z2767,(R Z6619 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R Z7539 u88 88),(R u65 Z237 65)⟩,⟨(R u26 Z1292 26),(R Z4998 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨(R Z2986 u60 60),Z6978,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z472,Z4194,Z7672,Z472⟩,⟨Z1480,(R Z5145 u78 78),Z1480,Z1480⟩,⟨Z2339,(R Z6190 u82 82),Z2339,Z2339⟩,⟨Z3218,Z7097,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z752 79),Z4652,Z7829,(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),Z5309,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z7202 u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7380 u116 116),(R u65 Z28 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4885,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2032,(R Z5724 u102 102),Z2032,Z2032⟩,⟨(R u127 Z2834 127),(R Z6663 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R Z7575 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1308 26),(R (R Z5026 u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2167,Z6050,Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z7000,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4342,Z7710,(R u79 Z551 79)⟩,⟨Z1504,(R Z5175 u78 78),Z1504,Z1504⟩,⟨Z2358,(R Z6227 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7120,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4736 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5459,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2540 113),Z6507,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R (R Z7224 u82 82) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7445,(R u65 Z66 65)⟩,⟨(R Z1177 u88 88),(R (R Z4913 u76 76) u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2048 36),Z5749,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2877,Z6893,Z2877,Z2877⟩⟩,⟨⟨(R Z374 u4 4),(R (R Z4086 u76 76) u102 102),(R Z7609 u116 116),(R Z374 u4 4)⟩,⟨Z1381,(R Z5053 u76 76),Z1381,Z1381⟩,⟨Z2229,Z6099,Z2229,Z2229⟩,⟨(R u63 Z3127 63),Z7036,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4478 u102 102),Z7755,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5215,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2380,Z6312,Z2380,Z2380⟩,⟨(R u127 Z3259 127),(R Z7149 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z926,(R Z4761 u78 78),Z926,Z926⟩,⟨Z1911,Z5493,Z1911,Z1911⟩,⟨Z2594,Z6556,Z2594,Z2594⟩,⟨Z3521,(R Z7250 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R Z7508 u88 88),(R u68 Z173 68)⟩,⟨(R Z1205 u22 22),(R Z4936 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2096,(R Z5807 u102 102),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6947 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),Z7642,(R u1 Z415 1)⟩,⟨Z1411,(R Z5116 u78 78),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6136,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3194,Z7061,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),Z4542,(R Z7794 u116 116),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R Z5278 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7174 u82 82) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z974,Z4810,Z974,Z974⟩,⟨Z1934,(R Z5624 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2707 49),Z6588,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R Z7276 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,Z7331,(R u1 Z8 1)⟩,⟨(R u86 Z1053 86),(R Z4869 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2007,Z5690,Z2007,Z2007⟩,⟨(R u86 Z2783 86),Z6627,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7549 u88 88) u116 116),Z247⟩,⟨(R u26 Z1296 26),(R Z5004 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2140 44),Z5853,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3002 124),Z6982,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4218 u102 102),Z7687,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1490,(R (R Z5159 u78 78) u102 102),Z1490,Z1490⟩,⟨Z2344,(R Z6202 u82 82),Z2344,Z2344⟩,⟨Z3222,(R Z7104 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),Z4680,Z7842,(R u15 Z759 15)⟩,⟨Z1783,Z5436,Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6436,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z7206 u82 82) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7395 u116 116),(R u65 Z32 65)⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨(R u36 Z2036 36),Z5729,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),Z6695,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R Z7585 u116 116),(R u79 Z331 79)⟩,⟨Z1341,(R Z5033 u76 76),Z1341,Z1341⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z7009,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4358,Z7717,(R Z562 u76 76)⟩,⟨(R u26 Z1512 26),(R Z5180 u78 78),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2362,Z6244,Z2362,Z2362⟩,⟨(R u63 Z3247 63),Z7127,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4742 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5474 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7228 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,Z7472,(R u1 Z100 1)⟩,⟨Z1187,(R (R Z4917 u76 76) u78 78),Z1187,Z1187⟩,⟨Z2065,(R Z5791 u102 102),Z2065,Z2065⟩,⟨Z2882,Z6900,Z2882,Z2882⟩⟩,⟨⟨(R Z378 u4 4),(R Z4093 u76 76),Z7616,(R Z378 u4 4)⟩,⟨Z1392,(R (R Z5064 u78 78) u102 102),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6106,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7040 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z682,Z4502,Z7764,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5238 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2397 u78 78),Z6335,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3263 127),Z7154,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z950,Z4769,Z950,Z950⟩,⟨(R Z1920 u102 102),Z5503,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),Z6562,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7255 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3832,(R Z7515 u88 88),(R (R u68 Z190 68) u100 100)⟩,⟨(R u26 Z1238 26),(R Z4959 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2108,(R Z5813 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z6955 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4142 u78 78),Z7648,(R u65 Z440 65)⟩,⟨(R u124 Z1438 124),(R Z5127 u78 78),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2300,Z6143,Z2300,Z2300⟩,⟨Z3199,(R Z7082 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z739 15),(R Z4593 u102 102),(R Z7800 u116 116),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2495,(R Z6387 u88 88),Z2495,Z2495⟩,⟨(R u127 Z3299 127),(R Z7178 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z981,Z4831,Z981,Z981⟩,⟨Z1938,Z5640,Z1938,Z1938⟩,⟨(R u113 Z2731 113),Z6595,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R (R Z7290 u82 82) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7346,(R u65 Z20 65)⟩,⟨Z1064,(R Z4873 u102 102),Z1064,Z1064⟩,⟨Z2016,Z5702,Z2016,Z2016⟩,⟨(R u86 Z2794 86),Z6640,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3976 u76 76),(R (R Z7561 u88 88) u116 116),(R Z270 u22 22)⟩,⟨(R u26 Z1300 26),(R Z5008 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2145,Z5863,Z2145,Z2145⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4242,(R Z7694 u116 116),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1494,(R (R Z5164 u78 78) u102 102),Z1494,Z1494⟩,⟨Z2349,(R Z6210 u82 82),Z2349,Z2349⟩,⟨Z3226,Z7108,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),Z5447,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2532 113),Z6464,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7213 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3743,Z7412,(R u1 Z41 1)⟩,⟨Z1141,Z4898,Z1141,Z1141⟩,⟨Z2040,Z5735,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6706 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4050 u76 76) u78 78),Z7590,(R u79 Z341 79)⟩,⟨Z1362,(R Z5039 u76 76),Z1362,Z1362⟩,⟨Z2181,Z6079,Z2181,Z2181⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7018,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4434 u102 102),Z7741,(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),(R Z5187 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,Z6256,Z2366,Z2366⟩,⟨(R u127 Z3251 127),Z7131,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,(R Z5478 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2548 49),Z6539,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7237 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R Z7494 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,(R Z4925 u76 76),Z1191,Z1191⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5797 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2888,(R Z6907 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u68 Z386 68),(R Z4098 u76 76),Z7629,(R u68 Z386 68)⟩,⟨(R u26 Z1396 26),(R Z5091 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 Z2243 44),(R Z6116 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3163 127),(R Z7044 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4522,Z7768,Z692⟩,⟨Z1628,Z5254,Z1628,Z1628⟩,⟨Z2401,(R Z6355 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7159,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z964,Z4800,Z964,Z964⟩,⟨Z1926,(R Z5599 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2636 113),Z6567,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3564,(R Z7264 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,(R Z7523 u88 88),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R (R Z4982 u76 76) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2113,Z5820,Z2113,Z2113⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4154 u78 78) u102 102),(R Z7657 u116 116),(R u65 Z449 65)⟩,⟨Z1464,(R Z5134 u78 78),Z1464,Z1464⟩,⟨Z2319,(R Z6159 u116 116),Z2319,Z2319⟩,⟨Z3203,(R Z7087 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4606 u102 102),(R Z7812 u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5292,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,(R Z6399 u88 88),Z2504,Z2504⟩,⟨Z3321,(R Z7184 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z995 u4 4),(R Z4840 u102 102),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z1942,Z5655,Z1942,Z1942⟩,⟨(R u113 Z2739 113),Z6604,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R Z7304 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z7358,(R u65 Z24 65)⟩,⟨(R u86 Z1112 86),Z4878,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2028,(R Z5719 u102 102),Z2028,Z2028⟩,⟨(R u63 Z2811 63),Z6648,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3998,(R (R Z7565 u88 88) u116 116),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1304 26),(R (R Z5022 u76 76) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 Z2150 44),Z6031,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6994,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4326,(R Z7702 u116 116),(R u15 Z524 15)⟩,⟨Z1499,(R Z5169 u78 78),Z1499,Z1499⟩,⟨Z2353,(R Z6220 u82 82),Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z7116,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5455 u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2536 113),Z6496,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7217 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7422,(R u1 Z45 1)⟩,⟨Z1155,(R (R Z4908 u76 76) u78 78),Z1155,Z1155⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨Z2866,(R Z6887 u88 88),Z2866,Z2866⟩⟩,⟨⟨Z349,(R Z4064 u76 76),Z7601,Z349⟩,⟨Z1369,(R Z5047 u76 76),Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z6091 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R Z7031 u116 116),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,Z7750,(R u15 Z634 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5210,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2370,Z6290,Z2370,Z2370⟩,⟨(R u127 Z3255 127),Z7136,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z922,(R Z4753 u78 78),Z922,Z922⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R u113 Z2572 113),Z6544,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3500,(R (R Z7245 u82 82) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7501 u88 88),(R u65 Z127 65)⟩,⟨Z1201,(R Z4930 u76 76),Z1201,Z1201⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5802 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2909 u88 88),(R (R Z6914 u82 82) u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u68 Z397 68),(R Z4108 u76 76),Z7633,(R u68 Z397 68)⟩,⟨Z1402,(R Z5097 u78 78),Z1402,Z1402⟩,⟨(R u44 Z2249 44),Z6130,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3175,(R Z7052 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z696,Z4534,Z7780,Z696⟩,⟨Z1644,Z5262,Z1644,Z1644⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7169,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z969,Z4806,Z969,Z969⟩,⟨Z1930,(R Z5619 u102 102),Z1930,Z1930⟩,⟨(R Z2669 u60 60),Z6576,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3575,(R Z7270 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R Z7529 u88 88),(R u65 Z225 65)⟩,⟨Z1287,(R Z4990 u76 76),Z1287,Z1287⟩,⟨Z2131,Z5828,Z2131,Z2131⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4170 u78 78),Z7665,Z459⟩,⟨Z1470,(R Z5141 u78 78),Z1470,Z1470⟩,⟨Z2329,(R Z6175 u82 82),Z2329,Z2329⟩,⟨Z3212,(R (R Z7092 u88 88) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),Z4630,Z7817,(R u79 Z748 79)⟩,⟨Z1737,Z5302,Z1737,Z1737⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7191 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z1023,Z4851,Z1023,Z1023⟩,⟨Z1950,Z5659,Z1950,Z1950⟩,⟨Z2750,Z6615,Z2750,Z2750⟩,⟨Z3632,(R Z7313 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7324,(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),Z4856,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2002,(R Z5679 u102 102),Z2002,Z2002⟩,⟨(R Z2776 u22 22),Z6622,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R Z7542 u88 88),(R u65 Z238 65)⟩,⟨(R u26 Z1293 26),(R Z4999 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2137 44),Z5847,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u124 Z2992 124),(R Z6979 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4202,Z7683,(R u26 Z475 26)⟩,⟨Z1481,(R Z5147 u78 78),Z1481,Z1481⟩,⟨Z2340,(R Z6194 u82 82),Z2340,Z2340⟩,⟨Z3219,Z7098,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z754 79),Z4658,(R Z7830 u116 116),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),Z5311,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2525 113),Z6422,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7203 u82 82) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7382,(R u65 Z29 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4886,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2033,Z5725,Z2033,Z2033⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4022,Z7576,(R u15 Z309 15)⟩,⟨(R u26 Z1309 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2168,Z6062,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z7001,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,Z7714,(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),(R Z5177 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2359,(R Z6230 u82 82),Z2359,Z2359⟩,⟨(R u63 Z3239 63),Z7121,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4738 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5460,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2541,Z6512,Z2541,Z2541⟩,⟨Z3463,(R Z7225 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7450 u116 116),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),(R (R Z4914 u76 76) u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2049 36),Z5751,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4087 u76 76) u102 102),Z7611,(R Z375 u4 4)⟩,⟨Z1388,(R Z5055 u76 76),Z1388,Z1388⟩,⟨Z2230,(R Z6102 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7037 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4482,(R Z7756 u116 116),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5218,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z6316,Z2386,Z2386⟩,⟨(R u127 Z3260 127),Z7150,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z940,(R Z4764 u78 78),Z940,Z940⟩,⟨Z1912,Z5496,Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R Z6558 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,(R Z7251 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3829,(R (R Z7509 u88 88) u116 116),(R u68 Z179 68)⟩,⟨(R Z1208 u22 22),(R Z4954 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2104,(R Z5808 u102 102),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6949 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4122 u78 78),Z7643,(R u1 Z426 1)⟩,⟨Z1425,(R (R Z5118 u78 78) u102 102),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6139,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3195,(R Z7065 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4544,(R Z7795 u116 116),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R Z5279 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2454,(R Z6375 u88 88),Z2454,Z2454⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7175 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z975,Z4812,Z975,Z975⟩,⟨Z1935,Z5632,Z1935,Z1935⟩,⟨(R u49 Z2713 49),(R Z6590 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3594,(R Z7277 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,Z7332,(R u1 Z12 1)⟩,⟨(R u86 Z1057 86),(R Z4870 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2009,Z5692,Z2009,Z2009⟩,⟨(R u86 Z2788 86),Z6628,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z260,Z3885,(R Z7550 u88 88),Z260⟩,⟨(R u26 Z1297 26),(R Z5005 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2141,Z5857,Z2141,Z2141⟩,⟨(R u124 Z3003 124),Z6984,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4230,Z7688,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1491,(R (R Z5160 u78 78) u102 102),Z1491,Z1491⟩,⟨Z2345,(R Z6203 u82 82),Z2345,Z2345⟩,⟨Z3223,Z7105,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z760 15),Z4682,(R Z7850 u116 116),(R u15 Z760 15)⟩,⟨Z1808,Z5440,Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6451,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7207 u82 82) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7396 u116 116),(R u65 Z34 65)⟩,⟨Z1130,Z4891,Z1130,Z1130⟩,⟨(R u36 Z2037 36),Z5732,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),Z6696,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4034,Z7587,(R u79 Z334 79)⟩,⟨Z1343,(R Z5036 u76 76),Z1343,Z1343⟩,⟨Z2172,Z6072,Z2172,Z2172⟩,⟨(R u124 Z3101 124),Z7012,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4366,(R Z7730 u116 116),(R u44 Z581 44)⟩,⟨(R u26 Z1513 26),(R Z5182 u78 78),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2363,Z6248,Z2363,Z2363⟩,⟨(R u127 Z3248 127),Z7128,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 (R Z1841 u4 4) 36),(R Z5475 u102 102),(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨(R u49 Z2545 49),Z6535,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7231 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7489 u88 88),(R u1 Z102 1)⟩,⟨Z1188,(R (R Z4918 u76 76) u78 78),Z1188,Z1188⟩,⟨Z2066,(R Z5792 u102 102),Z2066,Z2066⟩,⟨Z2883,(R Z6901 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R Z379 u4 4),(R Z4094 u76 76),Z7617,(R Z379 u4 4)⟩,⟨Z1393,(R Z5069 u78 78),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z6111,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7041 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,Z4510,Z7765,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5239,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6351 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3264,(R Z7155 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z952,Z4773,Z952,Z952⟩,⟨(R Z1922 u102 102),Z5505,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),Z6563,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3545,(R Z7256 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3841,(R (R Z7519 u88 88) u116 116),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u26 Z1239 26),(R Z4962 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2109,(R Z5815 u102 102),Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4146 u78 78),(R Z7649 u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5129 u78 78) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨Z3200,(R Z7083 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R Z4594 u102 102),Z7801,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6388 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3300 127),(R Z7180 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z983,Z4834,Z983,Z983⟩,⟨Z1939,Z5647,Z1939,Z1939⟩,⟨(R u113 Z2732 113),Z6599,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R (R Z7291 u82 82) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7350 u116 116),(R u65 Z21 65)⟩,⟨Z1075,(R Z4875 u102 102),Z1075,Z1075⟩,⟨Z2024,Z5704,Z2024,Z2024⟩,⟨(R u86 Z2797 86),(R Z6642 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3978 u78 78),(R Z7562 u88 88),(R Z272 u22 22)⟩,⟨(R u26 Z1301 26),(R Z5009 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2147 44),Z5870,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3031 63),Z6991,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4250,Z7695,Z512⟩,⟨Z1495,(R Z5165 u78 78),Z1495,Z1495⟩,⟨Z2350,(R Z6211 u82 82),Z2350,Z2350⟩,⟨Z3227,Z7111,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),Z4694,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),Z5450,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2533 113),Z6466,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R (R Z7214 u82 82) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,Z7413,(R u1 Z42 1)⟩,⟨Z1151,Z4902,Z1151,Z1151⟩,⟨(R u36 Z2041 36),Z5737,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2855,(R Z6707 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4052 u76 76) u78 78),(R Z7594 u116 116),(R u79 Z343 79)⟩,⟨Z1363,(R Z5041 u76 76),Z1363,Z1363⟩,⟨Z2182,Z6087,Z2182,Z2182⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7019 u116 116),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z620 15),Z4438,Z7744,(R u15 Z620 15)⟩,⟨Z1530,(R Z5189 u78 78),Z1530,Z1530⟩,⟨Z2367,Z6260,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7133,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z878 26),(R Z4747 u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1880,(R Z5480 u102 102),Z1880,Z1880⟩,⟨(R u49 Z2549 49),Z6540,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7238 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3797,(R (R Z7498 u88 88) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,(R Z4926 u76 76),Z1192,Z1192⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5798 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2899,(R Z6909 u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z390 68),(R Z4100 u76 76),(R Z7630 u116 116),(R u68 Z390 68)⟩,⟨(R u26 Z1397 26),(R (R Z5093 u78 78) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6119,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3164 127),(R Z7046 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4524,Z7774,Z693⟩,⟨Z1629,(R Z5259 u102 102),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6356 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7160 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z965,Z4801,Z965,Z965⟩,⟨Z1927,Z5601,Z1927,Z1927⟩,⟨(R Z2645 u116 116),Z6568,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3566,(R Z7265 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3854,(R Z7524 u88 88),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z4984 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2116,Z5823,Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z6964,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4155 u78 78) u102 102),Z7659,(R u65 Z450 65)⟩,⟨Z1465,(R Z5135 u78 78),Z1465,Z1465⟩,⟨Z2326,Z6163,Z2326,Z2326⟩,⟨Z3208,(R Z7088 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),(R Z4610 u102 102),Z7813,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5294,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6400 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3324,(R (R Z7185 u82 82) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z996 u4 4),Z4842,(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z1943,Z5656,Z1943,Z1943⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7308 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R Z7359 u116 116),(R u65 Z25 65)⟩,⟨(R u86 Z1122 86),Z4879,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2029,(R Z5720 u102 102),Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6651,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z4002,(R Z7566 u88 88),Z300⟩,⟨(R u26 Z1305 26),(R (R Z5023 u76 76) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 Z2151 44),(R Z6034 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6997,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4328,Z7703,(R u15 Z529 15)⟩,⟨Z1500,(R Z5172 u78 78),Z1500,Z1500⟩,⟨Z2355,(R (R Z6222 u82 82) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7117,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4726,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1821 36),Z5456,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2537 113),Z6500,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7218 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,Z7434,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1167,(R (R Z4909 u76 76) u78 78),Z1167,Z1167⟩,⟨Z2045,Z5743,Z2045,Z2045⟩,⟨Z2871,Z6888,Z2871,Z2871⟩⟩,⟨⟨Z353,(R Z4078 u76 76),(R Z7602 u116 116),Z353⟩,⟨Z1370,(R Z5048 u76 76),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6095,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,Z7032,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R Z7751 u116 116),(R u79 Z656 79)⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨Z2372,Z6292,Z2372,Z2372⟩,⟨(R u127 Z3256 127),(R Z7142 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z923,(R Z4757 u78 78),Z923,Z923⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3510,(R Z7247 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R Z7502 u88 88),(R u65 Z128 65)⟩,⟨Z1202,(R Z4931 u76 76),Z1202,Z1202⟩,⟨Z2083,(R Z5803 u102 102),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6915 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4110 u76 76),Z7636,(R Z403 u88 88)⟩,⟨(R u26 Z1405 26),(R Z5098 u78 78),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6131,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3177,Z7055,Z3177,Z3177⟩⟩,⟨⟨Z697,Z4536,Z7781,Z697⟩,⟨(R Z1653 u88 88),Z5264,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7170 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z970,Z4807,Z970,Z970⟩,⟨Z1931,(R Z5620 u102 102),Z1931,Z1931⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3578,(R Z7272 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R Z7530 u88 88),(R u65 Z226 65)⟩,⟨(R u26 Z1289 26),(R Z4991 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2133,Z5832,Z2133,Z2133⟩,⟨(R u26 Z2972 26),Z6972,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4174 u78 78),Z7666,(R u26 Z462 26)⟩,⟨Z1471,(R Z5142 u78 78),Z1471,Z1471⟩,⟨Z2330,(R (R Z6178 u82 82) u88 88),Z2330,Z2330⟩,⟨Z3214,(R Z7094 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R Z7820 u116 116),(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5303,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),Z6411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7192 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z1037,Z4852,Z1037,Z1037⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨Z2753,Z6616,Z2753,Z2753⟩,⟨Z3635,(R (R Z7317 u88 88) u116 116),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7325,(R u1 Z6 1)⟩,⟨(R u86 Z1051 86),Z4858,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,Z5681,Z2004,Z2004⟩,⟨(R Z2778 u22 22),Z6623,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R (R Z7543 u88 88) u116 116),(R u65 Z239 65)⟩,⟨(R u26 Z1294 26),(R Z5001 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2138 44),Z5849,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2994 124),Z6980,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4206,(R Z7685 u116 116),(R u26 Z476 26)⟩,⟨Z1482,(R (R Z5157 u78 78) u102 102),Z1482,Z1482⟩,⟨Z2342,(R Z6195 u82 82),Z2342,Z2342⟩,⟨Z3220,Z7099,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),Z4662,(R Z7831 u116 116),(R u79 Z755 79)⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u113 Z2526 113),Z6423,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7204 u82 82) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7385 u116 116),(R u65 Z30 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4888,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2034,Z5726,Z2034,Z2034⟩,⟨(R u127 Z2840 127),(R Z6690 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4026,Z7577,(R u15 Z320 15)⟩,⟨(R u26 Z1311 26),(R Z5029 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2169,Z6063,Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z7002,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4350,(R Z7715 u116 116),(R u79 Z556 79)⟩,⟨(R u26 Z1507 26),(R Z5178 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2360,(R Z6240 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3241 63),Z7124,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z811,(R Z4739 u76 76),Z811,Z811⟩,⟨(R u36 Z1830 36),Z5461,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2542 49),Z6519,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,(R Z7226 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7465 u116 116),(R u65 Z70 65)⟩,⟨(R Z1180 u88 88),(R (R Z4915 u76 76) u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2050,(R Z5789 u102 102),Z2050,Z2050⟩,⟨Z2880,(R Z6898 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R Z376 u4 4),(R (R Z4088 u76 76) u102 102),Z7614,(R Z376 u4 4)⟩,⟨Z1389,(R Z5058 u78 78),Z1389,Z1389⟩,⟨Z2235,(R Z6103 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7038 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4492,Z7758,(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5219,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2395 u102 102),Z6320,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3261 127),Z7151,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z948,(R Z4765 u78 78),Z948,Z948⟩,⟨(R Z1918 u102 102),Z5499,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6559 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z7253 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3830,(R Z7512 u88 88),(R (R u68 Z188 68) u76 76)⟩,⟨Z1235,(R Z4955 u76 76),Z1235,Z1235⟩,⟨Z2105,(R Z5810 u102 102),Z2105,Z2105⟩,⟨Z2935,(R Z6951 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u78 78),Z7644,(R u65 Z434 65)⟩,⟨(R u124 Z1427 124),(R Z5120 u78 78),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6140,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3197,Z7071,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),Z4550,Z7796,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5280 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R Z6379 u88 88),Z2478,Z2478⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7176 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z977,Z4827,Z977,Z977⟩,⟨Z1936,Z5634,Z1936,Z1936⟩,⟨(R u49 Z2719 49),(R Z6591 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z7280 u82 82) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7340 u116 116),(R u1 Z18 1)⟩,⟨(R u86 Z1058 86),(R Z4871 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2013,Z5694,Z2013,Z2013⟩,⟨Z2790,Z6631,Z2790,Z2790⟩⟩,⟨⟨Z262,Z3915,(R Z7551 u88 88),Z262⟩,⟨(R u26 Z1298 26),(R Z5006 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2142,Z5859,Z2142,Z2142⟩,⟨(R u124 Z3005 124),Z6985,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4234,Z7689,(R (R Z509 u76 76) u90 90)⟩,⟨Z1492,(R (R Z5161 u78 78) u102 102),Z1492,Z1492⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨Z3224,Z7106,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),Z4684,Z7851,(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z5443,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),Z6455,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,(R (R Z7208 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7400 u88 88),Z35⟩,⟨Z1132,Z4893,Z1132,Z1132⟩,⟨Z2038,Z5733,Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z6700,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4038,Z7588,(R u79 Z335 79)⟩,⟨Z1355,(R Z5037 u76 76),Z1355,Z1355⟩,⟨Z2179,Z6075,Z2179,Z2179⟩,⟨(R u124 Z3110 124),(R Z7013 u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z586 u4 4),Z4422,Z7734,(R Z586 u4 4)⟩,⟨Z1516,(R Z5183 u78 78),Z1516,Z1516⟩,⟨Z2364,Z6250,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7129,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4744 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5476 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2546 49),Z6536,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R (R Z7235 u82 82) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7490 u88 88),(R u1 Z104 1)⟩,⟨Z1189,(R (R Z4920 u76 76) u78 78),Z1189,Z1189⟩,⟨Z2076,(R Z5793 u102 102),Z2076,Z2076⟩,⟨Z2884,(R (R Z6903 u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u68 Z380 68),(R Z4095 u76 76),Z7622,(R u68 Z380 68)⟩,⟨Z1394,(R Z5070 u78 78),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6112,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7042 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4518 u102 102),(R Z7766 u116 116),Z689⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6352 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3266 63),Z7156,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z961,(R Z4775 u102 102),Z961,Z961⟩,⟨Z1923,Z5507,Z1923,Z1923⟩,⟨(R u113 Z2634 113),Z6564,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3546,(R Z7258 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3842,(R Z7520 u88 88),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u26 Z1242 26),(R Z4963 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z6957 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4148 u78 78),Z7650,(R u65 Z446 65)⟩,⟨Z1447,(R Z5131 u78 78),Z1447,Z1447⟩,⟨Z2304,Z6155,Z2304,Z2304⟩,⟨Z3201,(R Z7084 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R Z4598 u102 102),(R Z7805 u116 116),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u108 108),(R Z6395 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3317,(R Z7181 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z985,Z4835,Z985,Z985⟩,⟨Z1940,Z5649,Z1940,Z1940⟩,⟨(R u113 Z2733 113),Z6600,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z7292 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7354,(R u65 Z22 65)⟩,⟨(R u86 Z1110 86),Z4876,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2025,(R Z5717 u102 102),Z2025,Z2025⟩,⟨(R Z2800 u102 102),(R Z6643 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3982,(R Z7563 u88 88),(R u86 Z276 86)⟩,⟨(R u26 Z1302 26),(R Z5011 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2148 44),Z5915,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3036 63),Z6992,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4318,Z7696,(R u15 Z518 15)⟩,⟨Z1496,(R Z5166 u78 78),Z1496,Z1496⟩,⟨Z2351,(R Z6212 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7114,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5451,Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6494,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7215 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,Z7416,(R u1 Z43 1)⟩,⟨Z1153,(R (R Z4904 u76 76) u78 78),Z1153,Z1153⟩,⟨(R u36 Z2042 36),Z5738,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2859,Z6711,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),(R Z4054 u76 76),Z7595,(R u79 Z344 79)⟩,⟨Z1364,(R Z5043 u76 76),Z1364,Z1364⟩,⟨(R Z2184 u108 108),Z6088,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),Z7020,(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R Z7745 u116 116),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R Z5191 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2368,Z6264,Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z7134 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4748 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1885,Z5481,Z1885,Z1885⟩,⟨(R u49 Z2550 49),Z6542,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7240 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R Z7499 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1199,(R (R Z4928 u76 76) u102 102),Z1199,Z1199⟩,⟨(R Z2080 u102 102),(R Z5799 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6910 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u68 Z392 68),(R Z4104 u76 76),(R Z7631 u116 116),(R u68 Z392 68)⟩,⟨Z1399,(R Z5095 u78 78),Z1399,Z1399⟩,⟨(R u44 Z2246 44),Z6123,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3165 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4528,Z7778,Z694⟩,⟨Z1630,Z5260,Z1630,Z1630⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6359 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z7162,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z966,Z4802,Z966,Z966⟩,⟨Z1928,Z5605,Z1928,Z1928⟩,⟨(R u36 Z2663 36),Z6572,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3572,(R Z7268 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,(R Z7527 u88 88),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),(R Z4987 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2122,Z5824,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6968 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4158 u78 78),Z7663,(R u65 Z452 65)⟩,⟨Z1468,(R Z5137 u78 78),Z1468,Z1468⟩,⟨Z2327,Z6164,Z2327,Z2327⟩,⟨Z3209,(R Z7089 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),(R Z4618 u102 102),(R Z7815 u116 116),(R u79 Z746 79)⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨(R u49 Z2509 49),Z6403,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7186 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1004 68),Z4846,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1944,Z5657,Z1944,Z1944⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,(R Z7309 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7367 u116 116),(R u65 Z26 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4880,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2030,(R Z5721 u102 102),Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6659,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4006,Z7567,(R u15 Z302 15)⟩,⟨(R u26 Z1306 26),(R (R Z5024 u76 76) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u44 Z2152 44),(R Z6035 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6998 u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4334 u102 102),Z7705,(R u15 Z531 15)⟩,⟨(R u26 Z1501 26),(R Z5173 u78 78),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2356,(R (R Z6223 u82 82) u116 116),Z2356,Z2356⟩,⟨(R u63 Z3236 63),Z7118,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4733 u76 76) u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5457,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2538 113),Z6504,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z7219 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,Z7440,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1168,(R (R Z4910 u76 76) u78 78),Z1168,Z1168⟩,⟨Z2046,Z5746,Z2046,Z2046⟩,⟨Z2872,Z6889,Z2872,Z2872⟩⟩,⟨⟨Z356,(R Z4080 u76 76),Z7604,Z356⟩,⟨Z1371,(R Z5050 u76 76),Z1371,Z1371⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R Z7034 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,Z7752,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5213 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,Z6310,Z2375,Z2375⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z924,(R (R Z4759 u78 78) u102 102),Z924,Z924⟩,⟨Z1896,Z5490,Z1896,Z1896⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,(R Z7248 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7504 u88 88),(R u65 Z129 65)⟩,⟨(R Z1203 u22 22),(R Z4933 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2089,(R Z5804 u102 102),Z2089,Z2089⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6929 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z406,(R Z4112 u76 76),(R Z7640 u116 116),Z406⟩,⟨(R u26 Z1406 26),(R Z5099 u78 78),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6132,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3182,Z7057,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),Z4538,(R Z7791 u116 116),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),Z5265,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7171 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z971,Z4808,Z971,Z971⟩,⟨Z1932,(R Z5621 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2705 49),Z6580,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7274 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R Z7532 u88 88),(R u65 Z227 65)⟩,⟨(R u26 Z1290 26),(R (R Z4993 u76 76) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2134,Z5839,Z2134,Z2134⟩,⟨(R u26 Z2983 26),Z6974,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4178 u78 78),Z7669,(R u26 Z465 26)⟩,⟨Z1478,(R Z5143 u78 78),Z1478,Z1478⟩,⟨Z2331,(R (R Z6179 u82 82) u88 88),Z2331,Z2331⟩,⟨Z3215,Z7095,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R Z7827 u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5304,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R Z7195 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z1038,Z4853,Z1038,Z1038⟩,⟨Z1978,Z5662,Z1978,Z1978⟩,⟨Z2755,(R Z6617 u116 116),Z2755,Z2755⟩,⟨Z3637,(R Z7318 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7329 u116 116),(R u1 Z7 1)⟩,⟨(R u86 Z1052 86),(R Z4868 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,Z5689,Z2006,Z2006⟩,⟨Z2781,Z6624,Z2781,Z2781⟩⟩,⟨⟨Z244,Z3880,(R Z7544 u88 88),Z244⟩,⟨(R u26 Z1295 26),(R (R Z5003 u76 76) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2139 44),Z5851,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2997,Z6981,Z2997,Z2997⟩⟩,⟨⟨(R u26 Z478 26),Z4210,(R Z7686 u116 116),(R u26 Z478 26)⟩,⟨Z1483,(R (R Z5158 u78 78) u102 102),Z1483,Z1483⟩,⟨Z2343,(R Z6200 u82 82),Z2343,Z2343⟩,⟨Z3221,Z7100,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z757 79),Z4676,Z7832,(R u79 Z757 79)⟩,⟨(R u36 Z1770 36),(R Z5434 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2527 113),Z6435,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7205 u82 82) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7392 u116 116),(R u65 Z31 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4889,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u36 Z2035 36),Z5728,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2841 127),(R Z6691 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,Z7578,(R u79 Z328 79)⟩,⟨(R u26 Z1314 26),(R Z5032 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2170,Z6064,Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R Z7006 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4354,Z7716,(R u79 Z557 79)⟩,⟨Z1510,(R Z5179 u78 78),Z1510,Z1510⟩,⟨Z2361,Z6242,Z2361,Z2361⟩,⟨(R u63 Z3244 63),(R Z7125 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5463,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2543 49),(R Z6522 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7227 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7471 u116 116),Z88⟩,⟨Z1181,(R (R Z4916 u76 76) u78 78),Z1181,Z1181⟩,⟨Z2064,(R Z5790 u102 102),Z2064,Z2064⟩,⟨Z2881,Z6899,Z2881,Z2881⟩⟩,⟨⟨Z377,(R Z4092 u76 76),(R Z7615 u116 116),Z377⟩,⟨Z1390,(R Z5062 u78 78),Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R Z6104 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4498,(R Z7763 u116 116),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5236,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6323,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3262 127),Z7152,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z949,(R Z4767 u78 78),Z949,Z949⟩,⟨(R Z1919 u102 102),Z5500,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6560 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R (R Z7254 u82 82) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3831,(R Z7514 u88 88),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u26 Z1236 26),(R (R Z4957 u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2107,(R Z5811 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6952 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4138 u78 78),Z7645,(R u65 Z437 65)⟩,⟨(R u124 Z1429 124),(R Z5123 u78 78),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨Z3198,Z7075,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4552,Z7799,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2494,(R Z6380 u88 88),Z2494,Z2494⟩,⟨(R u127 Z3298 127),(R Z7177 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z979,(R Z4829 u102 102),Z979,Z979⟩,⟨Z1937,Z5635,Z1937,Z1937⟩,⟨(R u113 Z2727 113),(R Z6592 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R (R Z7287 u82 82) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7344,(R u65 Z19 65)⟩,⟨(R u86 Z1059 86),(R Z4872 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2015,Z5695,Z2015,Z2015⟩,⟨(R u86 Z2792 86),Z6639,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3927,(R Z7556 u88 88),(R Z268 u22 22)⟩,⟨(R u26 Z1299 26),(R Z5007 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2144,Z5861,Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z6989 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4238,Z7690,(R (R Z510 u78 78) u90 90)⟩,⟨Z1493,(R (R Z5162 u78 78) u102 102),Z1493,Z1493⟩,⟨Z2348,(R Z6207 u82 82),Z2348,Z2348⟩,⟨Z3225,Z7107,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4690,(R Z7852 u116 116),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5445 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6460,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R Z7404 u88 88),(R u1 Z40 1)⟩,⟨Z1135,Z4894,Z1135,Z1135⟩,⟨Z2039,Z5734,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z6703 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,Z7589,(R u79 Z340 79)⟩,⟨Z1356,(R Z5038 u76 76),Z1356,Z1356⟩,⟨Z2180,Z6076,Z2180,Z2180⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),Z7014,(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨Z618,Z4426,(R Z7738 u116 116),Z618⟩,⟨(R u26 Z1519 26),(R Z5186 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2365,Z6255,Z2365,Z2365⟩,⟨(R u127 Z3250 127),Z7130,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z5477 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2547 49),Z6538,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7236 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3793,(R Z7491 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1190,(R Z4922 u76 76),Z1190,Z1190⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5796 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2885,(R Z6906 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z383,(R Z4096 u76 76),(R Z7627 u116 116),Z383⟩,⟨(R u26 Z1395 26),(R Z5090 u78 78),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2241,(R Z6115 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4520 u102 102),(R Z7767 u116 116),Z691⟩,⟨Z1627,(R Z5249 u102 102),Z1627,Z1627⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6354 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3267 63),Z7157,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z963,Z4777,Z963,Z963⟩,⟨Z1925,(R Z5589 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2635 113),Z6566,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,(R (R Z7262 u82 82) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3847,(R Z7522 u88 88),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1274,(R Z4965 u76 76),Z1274,Z1274⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z6960,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u78 78) u102 102),Z7653,(R u65 Z447 65)⟩,⟨Z1452,(R Z5132 u78 78),Z1452,Z1452⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨Z3202,(R Z7085 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z743 79),(R Z4600 u102 102),Z7806,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5289,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6396 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3320,(R Z7182 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z988,Z4838,Z988,Z988⟩,⟨Z1941,(R Z5654 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2738 113),Z6603,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,Z7300,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z7355,(R u65 Z23 65)⟩,⟨(R u86 Z1111 86),Z4877,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2027,(R Z5718 u102 102),Z2027,Z2027⟩,⟨Z2806,Z6647,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z285 86),Z3990,(R (R Z7564 u88 88) u116 116),(R u86 Z285 86)⟩,⟨(R u26 Z1303 26),(R (R Z5021 u76 76) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 Z2149 44),Z6030,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4322,Z7698,(R u15 Z519 15)⟩,⟨Z1497,(R Z5168 u78 78),Z1497,Z1497⟩,⟨Z2352,(R Z6219 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7115 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4710,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1819 36),Z5453,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2535 113),Z6495,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7216 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R Z7420 u116 116),(R u1 Z44 1)⟩,⟨Z1154,(R (R Z4906 u76 76) u78 78),Z1154,Z1154⟩,⟨(R u36 Z2043 36),Z5739,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2860,(R Z6884 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),(R Z4062 u76 76),Z7596,(R u79 Z346 79)⟩,⟨Z1366,(R Z5044 u76 76),Z1366,Z1366⟩,⟨(R Z2185 u108 108),(R Z6090 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),Z7021,(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,Z7746,(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),Z5209,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2369,Z6272,Z2369,Z2369⟩,⟨(R u127 Z3254 127),Z7135,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨Z1892,Z5485,Z1892,Z1892⟩,⟨(R u49 Z2551 49),Z6543,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z7241 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7500 u88 88),(R u65 Z126 65)⟩,⟨Z1200,(R Z4929 u76 76),Z1200,Z1200⟩,⟨(R Z2081 u100 100),(R Z5801 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6913 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z394,(R Z4106 u76 76),Z7632,Z394⟩,⟨Z1400,(R Z5096 u78 78),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6128,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3166 127),(R Z7051 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4532,(R Z7779 u116 116),Z695⟩,⟨Z1631,Z5261,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6360 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7167 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z967,(R Z4804 u102 102),Z967,Z967⟩,⟨Z1929,(R Z5618 u102 102),Z1929,Z1929⟩,⟨(R u36 Z2666 36),Z6574,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3574,(R (R Z7269 u82 82) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R (R Z7528 u88 88) u116 116),(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),(R Z4988 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z6970,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4168 u78 78),(R Z7664 u116 116),Z455⟩,⟨Z1469,(R (R Z5139 u78 78) u102 102),Z1469,Z1469⟩,⟨Z2328,(R Z6170 u82 82),Z2328,Z2328⟩,⟨Z3210,(R Z7091 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R Z7816 u116 116),(R u79 Z747 79)⟩,⟨(R u36 Z1723 36),Z5299,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2510 49),Z6407,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z7187 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4850 u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1945,Z5658,Z1945,Z1945⟩,⟨(R u113 Z2745 113),Z6614,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7310 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R Z7374 u116 116),(R u65 Z27 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4883,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2031 36),(R Z5722 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2826 63),Z6660,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4008,Z7571,(R u15 Z305 15)⟩,⟨(R u26 Z1307 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6999,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4338,(R Z7709 u116 116),(R u79 Z550 79)⟩,⟨Z1503,(R Z5174 u78 78),Z1503,Z1503⟩,⟨Z2357,(R Z6226 u82 82),Z2357,Z2357⟩,⟨(R u63 Z3237 63),Z7119,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4734 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1824 36),Z5458,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2539 113),Z6506,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3460,(R Z7220 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3761,Z7443,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1176 u88 88),(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2047 36),Z5747,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2875,Z6891,Z2875,Z2875⟩⟩,⟨⟨Z369,(R (R Z4085 u76 76) u102 102),Z7608,Z369⟩,⟨Z1375,(R Z5051 u76 76),Z1375,Z1375⟩,⟨(R u44 Z2191 44),Z6098,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3126 63),(R Z7035 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4472,Z7753,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5214,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z6311,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z7146,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z925,(R Z4760 u78 78),Z925,Z925⟩,⟨Z1897,Z5491,Z1897,Z1897⟩,⟨(R (R Z2593 u82 82) u116 116),Z6555,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3519,(R Z7249 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7505 u88 88),(R u65 Z130 65)⟩,⟨(R Z1204 u22 22),(R Z4934 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2095,(R Z5806 u102 102),Z2095,Z2095⟩,⟨Z2912,(R Z6943 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4118 u76 76),Z7641,(R u1 Z414 1)⟩,⟨(R u26 Z1408 26),(R Z5101 u78 78),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u44 Z2255 44),Z6135,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3185,Z7060,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z727 15),Z4540,Z7792,(R u15 Z727 15)⟩,⟨Z1655,(R Z5277 u102 102),Z1655,Z1655⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z7172,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z972,Z4809,Z972,Z972⟩,⟨Z1933,(R Z5622 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2706 49),Z6587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R (R Z7275 u82 82) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R (R Z7536 u88 88) u116 116),(R u65 Z232 65)⟩,⟨(R u26 Z1291 26),(R Z4995 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2135,Z5840,Z2135,Z2135⟩,⟨(R u26 Z2984 26),Z6975,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4186 u78 78),(R Z7670 u116 116),(R u26 Z471 26)⟩,⟨Z1479,(R Z5144 u78 78),Z1479,Z1479⟩,⟨Z2338,(R Z6186 u82 82),Z2338,Z2338⟩,⟨Z3216,Z7096,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),Z4646,Z7828,(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5307,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R (R Z7199 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z1044 u22 22),Z4854,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1998,(R Z5676 u102 102),Z1998,Z1998⟩,⟨Z2764,(R Z6618 u116 116),Z2764,Z2764⟩,⟨Z3639,Z7321,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29532 ok29532)
